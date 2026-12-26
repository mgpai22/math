// verify_dual_mps: exact check of prices, or of a Farkas ray, against the decimal text of an MPS file.
//
//   verify_dual_mps MODEL PRICES.f64 [--tail F] [--delta F] [--eps E]     D_0 and D_eps = D_0 - eps * norm1(y)
//   verify_dual_mps MODEL RAY.f64 --farkas                                no plan exists for any row widening below eps_min
//   verify_dual_mps MODEL --empty-box                                     some column has lower bound > upper bound
//   verify_dual_mps MODEL --parse-only                                    read, count, fingerprint
//   --prices-dict F may replace the .f64 file. Lines: "P <k> <num>/<den>" with k = 0, 1, 2, ..., and "R <row> <k>".
//   common: [--dialect KEY=VALUE]... [--expect KEY=VALUE|KEY=@FILE]... [--json F] [--dump F [--dump-rows F]] [--threads N]
//
// Exit 0: every check passed. Exit 1: a check failed. Exit 2: input or usage rejected.
// The model is held in memory by columns, as indices into a table of distinct literals. All arithmetic is GMP. Numbers whose
// denominator is 2^p 5^q are added as integers over the common denominator, all other numbers as mpq. No floating-point
// operation takes part in any check. This file shares no code with the lifter or with verify_primal_mps.cpp. The rules for
// the MPS text are in SPEC.md.
#include <gmpxx.h>

#include <fcntl.h>
#include <malloc.h>
#include <signal.h>
#include <spawn.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <deque>
#include <fstream>
#include <future>
#include <iostream>
#include <list>
#include <map>
#include <mutex>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

extern char** environ;
namespace {
using Str = std::string;
using View = std::string_view;
using Big = mpz_class;
using Frac = mpq_class;

struct Refuse : std::runtime_error { using std::runtime_error::runtime_error; };      // the input is not accepted
struct RefuseLine : Refuse { uint64_t line; RefuseLine(uint64_t n, const Str& s) : Refuse(s), line(n) {} };

Str str(View v) { return Str(v); }

// ================================================================ files

// SHA-256 as a stream. The constants are computed from their definition in FIPS 180-4: the first 32 bits behind the binary point
// of the square roots (start value) and cube roots (rounds) of the first primes, as integer roots in GMP.
class Digester {
    using Word = uint32_t;
    std::array<Word, 64> round_;
    std::array<Word, 8> state_;
    Str open_;                                               // bytes of the unfinished block
    uint64_t bytes_ = 0;

    static Word turn(Word v, unsigned by) { return (v >> by) | (v << (32 - by)); }
    static Word root_bits(unsigned prime, unsigned degree) {
        Big r = prime;
        r <<= 32 * degree;
        mpz_root(r.get_mpz_t(), r.get_mpz_t(), degree);      // floor(prime^(1/degree) * 2^32)
        return Word(mpz_fdiv_ui(r.get_mpz_t(), uint64_t(1) << 32));
    }
    void absorb(const uint8_t* at) {
        std::array<Word, 16> ring;                           // message schedule, 16 words at a time
        for (Word& v : ring) { Word x; memcpy(&x, at, 4); v = __builtin_bswap32(x); at += 4; }
        auto [a, b, c, d, e, f, g, h] = state_;
        for (unsigned t = 0; t < 64; ++t) {
            if (t > 15) {
                const Word p = ring[(t + 1) & 15], q = ring[(t + 14) & 15];
                ring[t & 15] += (turn(p, 7) ^ turn(p, 18) ^ (p >> 3)) + ring[(t + 9) & 15] + (turn(q, 17) ^ turn(q, 19) ^ (q >> 10));
            }
            h += (turn(e, 6) ^ turn(e, 11) ^ turn(e, 25)) + (g ^ (e & (f ^ g))) + round_[t] + ring[t & 15];
            d += h;
            h += (turn(a, 2) ^ turn(a, 13) ^ turn(a, 22)) + ((a & b) | (c & (a | b)));
            const Word last = h;
            h = g; g = f; f = e; e = d; d = c; c = b; b = a; a = last;
        }
        const std::array<Word, 8> next = {a, b, c, d, e, f, g, h};
        for (size_t i = 0; i < 8; ++i) state_[i] += next[i];
    }

public:
    Digester() {
        unsigned prime = 1;
        for (size_t i = 0; i < 64; ++i) {
            for (bool found = false; !found;) { ++prime; found = true; for (unsigned q = 2; q * q <= prime; ++q) if (prime % q == 0) found = false; }
            round_[i] = root_bits(prime, 3);
            if (i < 8) state_[i] = root_bits(prime, 2);
        }
    }
    void take(View v) {
        bytes_ += v.size();
        if (!open_.empty()) {
            const size_t fill = std::min(v.size(), 64 - open_.size());
            open_.append(v.substr(0, fill));
            v.remove_prefix(fill);
            if (open_.size() < 64) return;
            absorb(reinterpret_cast<const uint8_t*>(open_.data()));
            open_.clear();
        }
        while (v.size() >= 64) { absorb(reinterpret_cast<const uint8_t*>(v.data())); v.remove_prefix(64); }
        open_.assign(v);
    }
    Str finish() {
        const uint64_t length = __builtin_bswap64(bytes_ << 3);
        Str end(1, '\x80');
        end.append((119 - bytes_ % 64) % 64, '\0').append(reinterpret_cast<const char*>(&length), 8);
        take(end);
        std::ostringstream s;
        for (Word v : state_) { s.width(8); s.fill('0'); s << std::hex << v; }
        return s.str();
    }
};

// Bytes of a regular file or of a pipe. gzip, bzip2 and zstd data pass through the external program. The magic bytes choose it for
// text. For binary64 data the suffix of the name does, because a value may start with any bytes. There is one open() and one pass:
// the bytes that enter the digest are the bytes that the decompressor or the parser receives.
enum class Content { text, binary };
class Source {
    Str path_;
    int file_, out_ = -1;
    pid_t pid_ = -1;
    Digester sum_;
    std::future<bool> tap_;                                  // false after a read error
    bool done_ = false;

    static size_t fill(int fd, char* to, size_t want) {      // stops early only at the end
        size_t got = 0;
        while (got < want) {
            const ssize_t k = ::read(fd, to + got, want - got);
            if (k > 0) got += size_t(k);
            else if (k == 0) break;
            else if (errno != EINTR) throw Refuse(Str("read: ") + strerror(errno));
        }
        return got;
    }
    bool tap(Str head, int sink) {
        bool good = true, open = true;
        for (Str piece = std::move(head); !piece.empty();) {
            sum_.take(piece);
            for (View left = piece; open && !left.empty();) {
                const ssize_t k = ::write(sink, left.data(), left.size());
                if (k > 0) left.remove_prefix(size_t(k));
                else if (errno != EINTR) open = false;       // the other side ended. Its exit code counts. The digest goes on
            }
            piece.resize(size_t(3) << 18);
            try { piece.resize(fill(file_, piece.data(), piece.size())); } catch (const Refuse&) { good = false; piece.clear(); }
        }
        close(sink);
        return good;
    }

public:
    explicit Source(const Str& path, Content content = Content::text) : path_(path), file_(::open(path.c_str(), O_RDONLY | O_CLOEXEC)) {
        struct stat info;
        if (file_ < 0) throw Refuse(path + ": " + strerror(errno));
        if (fstat(file_, &info) || !(S_ISREG(info.st_mode) || S_ISFIFO(info.st_mode))) throw Refuse(path + ": not a regular file and not a pipe");
        Str magic(6, '\0');
        magic.resize(fill(file_, magic.data(), magic.size()));
        Str tool;
        const auto named = [&](const Str& suffix) { return path.size() > suffix.size() && path.compare(path.size() - suffix.size(), suffix.size(), suffix) == 0; };
        if (content == Content::binary) tool = named(".gz") ? "gzip" : named(".bz2") ? "bzip2" : named(".zst") ? "zstd" : "";
        else if (magic.compare(0, 2, "\x1f\x8b") == 0) tool = "gzip";
        else if (magic.compare(0, 3, "BZh") == 0) tool = "bzip2";
        else if (magic.compare(0, 4, "\x28\xb5\x2f\xfd") == 0) tool = "zstd";
        const auto channel = [] { std::array<int, 2> e; if (pipe2(e.data(), O_CLOEXEC)) throw Refuse("pipe: " + Str(strerror(errno))); fcntl(e[1], F_SETPIPE_SZ, 1 << 20); return e; };
        const auto up = channel();
        out_ = up[0];
        if (!tool.empty()) {
            const auto down = channel();
            posix_spawn_file_actions_t act;
            posix_spawn_file_actions_init(&act);
            posix_spawn_file_actions_adddup2(&act, up[0], 0);
            posix_spawn_file_actions_adddup2(&act, down[1], 1);
            posix_spawnattr_t attr;
            posix_spawnattr_init(&attr);
            sigset_t normal;
            sigemptyset(&normal);
            sigaddset(&normal, SIGPIPE);
            posix_spawnattr_setsigdefault(&attr, &normal);
            posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETSIGDEF);
            Str flag = "-dc";
            char* argv[] = {tool.data(), flag.data(), nullptr};
            const int err = posix_spawnp(&pid_, tool.c_str(), &act, &attr, argv, environ);
            posix_spawnattr_destroy(&attr);
            posix_spawn_file_actions_destroy(&act);
            close(up[0]);
            close(down[1]);
            out_ = down[0];
            if (err) throw Refuse(tool + ": " + strerror(err));
        }
        tap_ = std::async(std::launch::async, &Source::tap, this, std::move(magic), up[1]);
    }
    ~Source() {
        if (out_ >= 0) close(out_);
        if (tap_.valid()) tap_.wait();
        if (file_ >= 0) close(file_);
    }
    Source(const Source&) = delete;
    Source& operator=(const Source&) = delete;

    // Appends up to `want` bytes. False at the end of the file, after the decompressor ended without an error.
    bool append(Str& to, size_t want) {
        if (done_) return false;
        const size_t old = to.size();
        to.resize(old + want);
        const size_t got = fill(out_, to.data() + old, want);
        to.resize(old + got);
        if (got == want) return true;
        done_ = true;
        if (pid_ > 0) {
            int code = 0;
            waitpid(pid_, &code, 0);
            if (code) throw Refuse(path_ + ": the decompressor reports damaged or truncated data");
        }
        if (!tap_.get()) throw Refuse(path_ + ": read error");
        return false;
    }
    Str rest() { Str all; while (append(all, size_t(1) << 22)) {} return all; }
    // The digest of the raw bytes, after a pass over everything that nobody asked for.
    Str digest() { for (Str skip; append(skip, size_t(1) << 20); skip.clear()) {} return sum_.finish(); }
};

// ================================================================ numbers

const Big& pow5(uint32_t k) {
    static const std::vector<Big> small = [] { std::vector<Big> v{1}; while (v.size() < 512) v.push_back(v.back() * 5); return v; }();
    if (k < small.size()) return small[k];
    thread_local Big large;
    mpz_ui_pow_ui(large.get_mpz_t(), 5, k);
    return large;
}
// n / (2^p 5^q), reduced
Frac fraction(const Big& n, uint32_t p, uint32_t q) {
    Frac f;
    f.get_num() = n;
    f.get_den() = pow5(q);
    f.get_den() <<= p;
    f.canonicalize();
    return f;
}

constexpr uint64_t MERSENNE = 2305843009213693951ull;       // 2^61 - 1
uint64_t times(uint64_t a, uint64_t b) {                     // the high part counts once more, because 2^61 = 1
    const unsigned __int128 v = (unsigned __int128)a * b;
    return (uint64_t(v & MERSENNE) + uint64_t(v >> 61)) % MERSENNE;
}
uint64_t inverse(uint64_t a) {                               // extended Euclid
    __int128 r0 = MERSENNE, r1 = a, s0 = 0, s1 = 1;
    while (r1) { const __int128 k = r0 / r1; std::swap(r0 -= k * r1, r1); std::swap(s0 -= k * s1, s1); }
    return uint64_t((s0 % (__int128)MERSENNE + MERSENNE) % MERSENNE);
}
uint64_t reduce(const Frac& f) {
    return times(mpz_fdiv_ui(f.get_num_mpz_t(), MERSENNE), inverse(mpz_fdiv_ui(f.get_den_mpz_t(), MERSENNE)));
}
uint64_t scramble(uint64_t z) {                              // splitmix64
    z += 0x9e3779b97f4a7c15u;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
    z = (z ^ z >> 27) * 0x94d049bb133111ebu;
    return z ^ z >> 31;
}
uint64_t mark(uint64_t tag, uint64_t row, uint64_t col, uint64_t factor) {
    return times(scramble(scramble(scramble(tag) ^ row) ^ col) % MERSENNE, factor);
}
struct Print {                                               // sum modulo 2^61 - 1
    uint64_t v = 0;
    void add(uint64_t x) { v = (v + x) % MERSENNE; }
};

// A decimal literal: num / 10^scale, or an infinity.
struct Literal {
    Big num;
    uint32_t scale = 0;
    int inf = 0;                                             // sign, when the literal stands for an infinite side
    bool word = false;                                       // written as inf or infinity
    uint64_t rest = 0;                                       // the value modulo 2^61 - 1
    Frac value() const { return fraction(num, scale, scale); }
};

constexpr long EXPONENT_LIMIT = 100000;
bool inf_by_size = true;

Literal literal(View text) {
    const Refuse bad("'" + str(text.substr(0, 80)) + "' is not a decimal number, or its exponent is outside -100000..100000");
    Literal out;
    size_t i = 0;
    const auto digit = [&](size_t k) { return k < text.size() && text[k] >= '0' && text[k] <= '9'; };
    const bool minus = !text.empty() && text[0] == '-';
    if (minus || (!text.empty() && text[0] == '+')) i = 1;
    if ((text.size() - i == 3 || text.size() - i == 8) && strncasecmp(text.data() + i, "infinity", text.size() - i) == 0) {
        out.word = true;
        out.inf = minus ? -1 : 1;
        return out;
    }
    Str digits;
    long exponent = 0;
    while (digit(i)) digits += text[i++];
    if (i < text.size() && text[i] == '.') for (++i; digit(i); --exponent) digits += text[i++];
    if (digits.empty()) throw bad;
    if (i < text.size()) {
        if (!strchr("eEdD", text[i])) throw bad;
        const size_t sign = ++i;
        if (i < text.size() && (text[i] == '-' || text[i] == '+')) ++i;
        size_t last = i;
        while (digit(last)) ++last;
        if (last == i || last != text.size()) throw bad;
        while (i + 1 < last && text[i] == '0') ++i;
        if (last - i > 9) throw bad;
        const long e = std::stol(str(text.substr(i)));
        exponent += text[sign] == '-' ? -e : e;
    }
    if (exponent > EXPONENT_LIMIT || exponent < -EXPONENT_LIMIT) throw bad;
    if (mpz_set_str(out.num.get_mpz_t(), digits.c_str(), 10)) throw bad;
    if (minus) out.num = -out.num;
    if (exponent > 0) out.num *= pow5(uint32_t(exponent)) << unsigned(exponent);
    else out.scale = uint32_t(-exponent);
    if (inf_by_size) {
        static const Big limit("100000000000000000000");
        const Big size = abs(out.num);
        if (size >= limit * (pow5(out.scale) << out.scale)) out.inf = sgn(out.num);
    }
    out.rest = reduce(out.value());
    return out;
}
// The shortest m, k with value = m * 10^k, written m or m e k.
Str shortest(const Frac& f) {
    if (f == 0) return "0";
    Big two, five;
    const mp_bitcnt_t p = mpz_remove(two.get_mpz_t(), f.get_den_mpz_t(), Big(2).get_mpz_t());
    const mp_bitcnt_t q = mpz_remove(five.get_mpz_t(), two.get_mpz_t(), Big(5).get_mpz_t());
    if (five != 1) throw std::logic_error("a model value is not decimal");
    long k = -long(std::max(p, q));
    Big ten, m;
    mpz_ui_pow_ui(ten.get_mpz_t(), 10, (unsigned long)-k);
    m = f.get_num() * (ten / f.get_den());
    Big stripped;
    k += long(mpz_remove(stripped.get_mpz_t(), m.get_mpz_t(), Big(10).get_mpz_t()));
    return stripped.get_str() + (k ? "e" + std::to_string(k) : "");
}

// ================================================================ exact sums

// General rationals. Each pile entry holds twice as many terms as the next, so long denominators meet late.
class Pile {
    std::vector<std::pair<uint64_t, Frac>> pile_;

public:
    bool empty() const { return pile_.empty(); }
    void clear() { pile_.clear(); }
    void add(Frac f, uint64_t weight = 1) {
        while (!pile_.empty() && pile_.back().first <= weight) { f += pile_.back().second; weight += pile_.back().first; pile_.pop_back(); }
        pile_.emplace_back(weight, std::move(f));
    }
    Frac total() const { Frac t; for (auto it = pile_.rbegin(); it != pile_.rend(); ++it) t += it->second; return t; }
};
// n / (2^p 5^q) + the rational pile
struct Sum {
    Big n;
    uint32_t p = 0, q = 0;
    Pile rest;
    void clear() { n = 0; p = q = 0; rest.clear(); }
    void add(Big& t, uint32_t tp, uint32_t tq) {             // t / (2^tp 5^tq). t is scratch space of the caller
        if (tq > q) { n *= pow5(tq - q); q = tq; }
        else if (tq < q) t *= pow5(q - tq);
        if (tp > p) { n <<= tp - p; p = tp; }
        else if (tp < p) t <<= p - tp;
        n += t;
    }
    void add(const Sum& o) { Big t = o.n; add(t, o.p, o.q); if (!o.rest.empty()) rest.add(o.rest.total(), UINT64_MAX / 2); }
    Frac total() const { Frac f = fraction(n, p, q); if (!rest.empty()) f += rest.total(); return f; }
};

// ================================================================ dialect

struct Dialect {
    enum Key { FORMAT, NEGUP, DUP, SETS, NROWS, INTDEF, INF, KEYS };
    static constexpr const char* name[KEYS] = {"format", "negup", "dup", "sets", "nrows", "intdef", "inf"};
    static constexpr const char* choice[KEYS][3] = {{"free", "fixed", nullptr}, {"reject", "zero", "minf"}, {"reject", "first", "sum"}, {"reject", "first", nullptr},
                                                    {"drop", "reject", nullptr}, {"reject", "one", "inf"}, {"1e20", "never", nullptr}};
    int pick[KEYS] = {};
    void set(const Str& s) {
        for (int k = 0; k < KEYS; ++k)
            for (int c = 0; c < 3; ++c)
                if (choice[k][c] && s == Str(name[k]) + "=" + choice[k][c]) { pick[k] = c; return; }
        throw Refuse("unknown dialect setting " + s);
    }
    Str get(int k) const { return choice[k][pick[k]]; }
    bool strict(Key k) const { return get(k) == "reject"; }
} dialect;

template <class F> void workers(unsigned count, F f) {       // f(worker) on `count` threads; the first exception is thrown again
    std::vector<std::future<void>> all;
    for (unsigned t = 0; t < count; ++t) all.push_back(std::async(std::launch::async, f, t));
    for (auto& x : all) x.wait();
    for (auto& x : all) x.get();
}

// ================================================================ names: buckets in one array

constexpr uint32_t NOBODY = 0xffffffffu;
class Register {
    Str text_;
    std::vector<uint64_t> page_;                             // name i starts at page_[i >> 16] + from_[i]
    std::vector<uint32_t> from_;
    std::vector<uint32_t> head_;                             // bucket b occupies slot_[head_[b] .. head_[b + 1])
    std::vector<uint32_t> slot_;
    int shift_ = 64;

    size_t bucket(View s) const { return size_t(std::hash<View>{}(s) * 0x9e3779b97f4a7c15u >> shift_); }
    uint64_t begin(size_t i) const { return page_[i >> 16] + from_[i]; }
    void end_name() {
        if (from_.size() % 65536 == 0) page_.push_back(text_.size());
        const uint64_t v = text_.size() - page_.back();
        if (v > 0xffffffffu) throw Refuse("65536 names in a row take more than 4 GiB");
        from_.push_back(uint32_t(v));
    }

public:
    Register() { end_name(); }
    size_t size() const { return from_.size() - 1; }
    View operator[](size_t i) const { const uint64_t a = begin(i); return View(text_).substr(a, begin(i + 1) - a); }
    void add(View s) { text_ += s; end_name(); }
    void forget_index() { head_ = {}; slot_ = {}; }

    // Returns the first index whose name occurred before, or NOBODY. Each thread fills its own range of buckets.
    uint32_t build(unsigned threads) {
        const size_t n = size();
        int bits = 1;
        while ((size_t(1) << bits) < n) ++bits;
        shift_ = 64 - bits;
        if (n < 100000) threads = 1;
        const size_t buckets = size_t(1) << bits;
        head_.assign(buckets + 1, 0);
        slot_.assign(n, NOBODY);
        const auto own = [&](unsigned t, auto f) {
            for (size_t i = 0; i < n; ++i) if (const size_t b = bucket((*this)[i]); b * threads / buckets == t) f(b, uint32_t(i));
        };
        workers(threads, [&](unsigned t) { own(t, [&](size_t b, uint32_t) { ++head_[b + 1]; }); });
        for (size_t b = 1; b <= buckets; ++b) head_[b] += head_[b - 1];
        std::vector<uint32_t> twice(threads, NOBODY);
        workers(threads, [&](unsigned t) {
            // The slots of a bucket fill from its end, so its start stays readable. Earlier names end up last.
            std::vector<uint8_t> used((buckets + threads - 1) / threads + 1);
            const size_t base = (buckets * t + threads - 1) / threads;
            own(t, [&](size_t b, uint32_t i) {
                uint32_t k = used[b - base];
                if (k == 255) for (k = 255; k < head_[b + 1] - head_[b] && slot_[head_[b + 1] - 1 - k] != NOBODY; ++k) {}
                else ++used[b - base];
                for (uint32_t e = 0; e < k; ++e) if ((*this)[slot_[head_[b + 1] - 1 - e]] == (*this)[i]) twice[t] = std::min(twice[t], i);
                slot_[head_[b + 1] - 1 - k] = i;
            });
        });
        return *std::min_element(twice.begin(), twice.end());
    }
    uint32_t find(View s) const {
        if (head_.empty()) return NOBODY;
        const size_t b = bucket(s);
        for (uint32_t i = head_[b]; i < head_[b + 1]; ++i) if ((*this)[slot_[i]] == s) return slot_[i];
        return NOBODY;
    }
};

// ================================================================ one data line

enum class Part { none, sense, objname, rows, columns, rhs, ranges, bounds, end };

struct Record {
    View type, owner, name[2], number[2];                    // owner: column in COLUMNS, set name in the other sections
    int pairs = 0;
    View note;                                               // first word of an inline comment
    View marker;                                             // 'INTORG' or 'INTEND'
};
bool needs_value(View type) { return !(type == "FR" || type == "MI" || type == "PL" || type == "BV"); }

struct Words { View w[8]; int n = 0, control = 8; };         // control: number of words before the first control character
Words split(View line) {
    static const auto kind = [] { std::array<uint8_t, 256> k{}; for (int c = 0; c < 33; ++c) k[size_t(c)] = 2; k[' '] = k['\t'] = 1; return k; }();
    Words out;
    size_t i = 0;
    const size_t e = line.size();
    while (true) {
        while (i < e && kind[uint8_t(line[i])] == 1) ++i;
        if (i == e) return out;
        const size_t a = i;
        while (i < e && kind[uint8_t(line[i])] == 0) ++i;
        if (out.n == 8) return out;                          // eight words are too many in every section
        out.w[out.n++] = line.substr(a, i - a);
        if (i < e && kind[uint8_t(line[i])] == 2) { out.control = out.n - 1; return out; }
    }
}
void refuse_control(const Words& w, int used) { if (w.control < used) throw Refuse("the line holds a control character"); }
void refuse_note(View line, View note) {                     // blanks and tabs may stand in a comment, other control characters may not
    for (char c : line.substr(size_t(note.data() - line.data()))) if (uint8_t(c) < 32 && c != '\t') throw Refuse("an inline comment holds a control character");
}
// Is `n` words a complete record? Then a next word that starts with * is a comment.
bool complete(Part part, int n, View type) {
    switch (part) {
        case Part::columns: return n == 3 || n == 5;
        case Part::bounds: return n >= (needs_value(type) ? 3 : 2);
        default: return n >= 2;
    }
}
Record free_record(View line, Part part) {
    Words w = split(line);
    Record r;
    const int dollar = part == Part::rows || part == Part::bounds ? 2 : 1;
    int n = 0;
    for (; n < w.n; ++n)
        if ((w.w[n][0] == '$' && n >= dollar) || (w.w[n][0] == '*' && complete(part, n, w.w[0]))) { r.note = w.w[n]; break; }
    refuse_control(w, n);
    if (!r.note.empty()) refuse_note(line, r.note);
    const auto wrong = [&] { return Refuse("a record with " + std::to_string(n) + " fields does not fit this section"); };
    if (n < 2) throw wrong();
    if (part == Part::rows) {
        if (n > 2) throw wrong();
        r.type = w.w[0];
        r.owner = w.w[1];
        return r;
    }
    if (part == Part::bounds) {
        r.type = w.w[0];
        const bool value = needs_value(r.type);
        if (n > 4 || (value && n < 3)) throw wrong();
        const int col = n == 2 || (value && n == 3) ? 1 : 2;
        if (col == 2) r.owner = w.w[1];
        r.name[0] = w.w[col];
        if (n > col + 1) r.number[0] = w.w[col + 1];
        r.pairs = 1;
        return r;
    }
    if (n > 5) throw wrong();
    int at = 0;
    if (n & 1) r.owner = w.w[at++];
    else if (part == Part::columns) throw wrong();
    if (part == Part::columns && n == 3 && w.w[1] == "'MARKER'") { r.marker = w.w[2]; return r; }
    for (; at < n; at += 2, ++r.pairs) { r.name[r.pairs] = w.w[at]; r.number[r.pairs] = w.w[at + 1]; }
    return r;
}
// Card columns 2-3, 5-12, 15-22, 25-36, 40-47, 50-61. A comment starts with $ in column 15 or 40. Its first eight columns are the note.
Record fixed_record(View line, Part part) {
    for (char c : line) if (uint8_t(c) < 32) throw Refuse("a fixed-format line holds a control character");
    View note;
    if (part != Part::rows)
        for (size_t c : {size_t(14), size_t(39)}) if (line.size() > c && line[c] == '$') { note = line.substr(c, 8); line = line.substr(0, c); break; }
    note = note.substr(0, note.find_last_not_of(' ') + 1);
    Str card(line);
    if (card.size() < 61) card.resize(61, ' ');
    static constexpr int span[6][2] = {{1, 2}, {4, 8}, {14, 8}, {24, 12}, {39, 8}, {49, 12}};
    View field[6];
    for (int f = 0; f < 6; ++f) {
        const View v = View(card).substr(size_t(span[f][0]), size_t(span[f][1]));
        const size_t last = v.find_last_not_of(' ');
        size_t first = 0;
        if (last != View::npos && (f == 0 || f == 3 || f == 5)) first = v.find_first_not_of(' ');
        const size_t len = last == View::npos ? 0 : last + 1 - first;
        field[f] = len ? line.substr(size_t(span[f][0]) + first, len) : View();
        for (int i = 0; i < span[f][1]; ++i) card[size_t(span[f][0] + i)] = ' ';
    }
    const size_t stray = card.find_first_not_of(' ');
    if (stray != Str::npos) throw Refuse("column " + std::to_string(stray + 1) + " belongs to no fixed-format field");
    Record r;
    r.note = note;
    r.type = field[0];
    r.owner = field[1];
    if (part == Part::columns && field[2] == "'MARKER'") { r.marker = field[4].empty() ? View("(nothing)") : field[4]; return r; }
    r.name[0] = field[2];
    r.number[0] = field[3];
    r.name[1] = field[4];
    r.number[1] = field[5];
    const bool second = !field[4].empty() || !field[5].empty(), first = !field[2].empty() || !field[3].empty();
    if ((part == Part::rows && (first || second)) || (part == Part::bounds && second) || (part != Part::rows && part != Part::bounds && !r.type.empty()))
        throw Refuse("a fixed-format field is filled that this section does not use");
    r.pairs = part == Part::rows ? 0 : second ? 2 : 1;
    return r;
}
Record parse_line(View line, Part part) { return dialect.pick[Dialect::FORMAT] ? fixed_record(line, part) : free_record(line, part); }

// ================================================================ the model

constexpr uint32_t COST = 0xfffffffeu, IGNORED = 0xfffffffdu, COUNT_LIMIT = 0xfffffff0u;

struct Slab {                                                // consecutive columns
    std::vector<uint32_t> row, lit, start;                   // entries of column c: start[c] .. start[c + 1]. COST sorts last
    size_t first = 0;                                        // index of its first column
    // filled by the tokeniser, consumed by the merge:
    std::shared_ptr<const Str> text;
    std::vector<View> name, word;
    struct Toggle { size_t before; bool on; uint64_t line; };
    std::vector<Toggle> toggle;                              // marker lines, by the number of runs before them
    uint64_t ignored = 0;
    std::exception_ptr error;
    size_t columns() const { return start.size() - 1; }
};

struct Model {
    Register rows, cols;                                     // rows holds the N rows too
    std::vector<uint32_t> n_rows;                            // name indices of the N rows, increasing
    uint32_t cost_row = NOBODY;                              // the one that is the objective
    std::vector<char> kind;                                  // L G E
    Str objective, objective_wanted;
    bool maximise = false;
    std::list<Slab> slabs;
    std::deque<Literal> lits;
    std::vector<uint32_t> rhs, range;                        // 0, or literal + 1
    enum : uint8_t { LOW = 1, UP = 2, LOW_INF = 4, UP_INF = 8, INT = 16 };
    std::vector<uint8_t> flags;
    std::vector<uint32_t> low, up;
    std::optional<uint32_t> offset;                          // literal of the RHS record on the objective
    uint64_t lines = 0, stored = 0, zeros = 0, nnz = 0, cost_nnz = 0, repeats = 0, ignored = 0, ignored_rows = 0, rhs_n = 0, range_n = 0, bound_n = 0, skipped = 0, infinite_n = 0;
    bool after = false;                                      // text follows ENDATA. It is not read
    Print print;

    size_t m() const { return kind.size(); }
    uint32_t meaning(uint32_t name) const {                  // constraint index, COST or IGNORED
        const auto it = std::lower_bound(n_rows.begin(), n_rows.end(), name);
        if (it == n_rows.end() || *it != name) return name - uint32_t(it - n_rows.begin());
        return name == cost_row ? COST : IGNORED;
    }
    View row_name(size_t i) const {                          // of a constraint
        size_t name = i;
        for (uint32_t n : n_rows) name += n <= name;
        return rows[name];
    }
    size_t n() const { return flags.size(); }
};

struct Range { std::optional<Frac> lo, hi; };

class Reader {
    Model& M;
    unsigned threads;
    std::unordered_map<Str, uint32_t> known;                 // literal text -> literal
    std::mutex literal_lock;
    std::deque<std::future<Slab>> pending;
    Part part = Part::none;
    Str last_column;
    bool open_column = false, integer = false;
    size_t integer_from = 0;
    std::vector<std::pair<size_t, size_t>> integers;
    std::optional<Str> set_name[3];
    bool seen[int(Part::end) + 1] = {};
    bool title = false, sense_known = false;
    Part awaiting = Part::none;
    const bool summing = dialect.get(Dialect::DUP) == "sum";

    uint32_t intern(View w) {
        const auto it = known.find(Str(w));
        if (it != known.end()) return it->second;
        M.lits.push_back(literal(w));
        const uint32_t id = uint32_t(M.lits.size() - 1);
        known.emplace(Str(w), id);
        return id;
    }

    // ---------------------------------------------------------------- COLUMNS

    Slab tokenise(std::shared_ptr<const Str> text, size_t from, size_t to, uint64_t line) const {
        Slab s;
        s.text = text;
        std::unordered_map<View, uint32_t> local;
        View current;
        bool open = false;
        size_t at = from;
        try {
            while (at < to) {
                size_t nl = text->find('\n', at);
                if (nl == Str::npos || nl > to) nl = to;
                View l(text->data() + at, nl - at);
                at = nl + 1;
                ++line;
                if (!l.empty() && l.back() == '\r') l.remove_suffix(1);
                if (l.find_first_not_of(" \t") == View::npos || l[0] == '*') continue;
                const Record r = parse_line(l, Part::columns);
                if (!r.marker.empty()) {
                    if (r.marker != "'INTORG'" && r.marker != "'INTEND'") throw Refuse("the marker " + str(r.marker) + " is not part of an LP");
                    s.toggle.push_back({s.name.size(), r.marker == "'INTORG'", line});
                    open = false;
                    continue;
                }
                if (!r.note.empty() && M.rows.find(r.note) != NOBODY) throw Refuse("'" + str(r.note) + "' may be a comment or a row name");
                if (r.owner.empty()) throw Refuse("the column name is missing");
                if (!open || current != r.owner) { current = r.owner; open = true; s.name.push_back(current); s.start.push_back(uint32_t(s.row.size())); }
                for (int k = 0; k < r.pairs; ++k) {
                    const uint32_t id = M.rows.find(r.name[k]);
                    if (id == NOBODY) throw Refuse("row " + str(r.name[k]) + " does not exist");
                    const auto [it, fresh] = local.try_emplace(r.number[k], uint32_t(s.word.size()));
                    if (fresh) {
                        if (literal(r.number[k]).word) throw Refuse("'" + str(r.number[k]) + "' is not a coefficient");
                        s.word.push_back(r.number[k]);
                    }
                    if (M.meaning(id) == IGNORED) { ++s.ignored; continue; }
                    s.row.push_back(M.meaning(id));
                    s.lit.push_back(it->second);
                }
            }
        } catch (const Refuse& e) { s.error = std::make_exception_ptr(RefuseLine(line, e.what())); }
        s.start.push_back(uint32_t(s.row.size()));
        return s;
    }
    void merge(Slab s) {
        if (s.error) std::rethrow_exception(s.error);
        std::vector<uint32_t> global(s.word.size());
        for (size_t i = 0; i < global.size(); ++i) global[i] = intern(s.word[i]);
        for (uint32_t& l : s.lit) l = global[l];
        M.stored += s.row.size();
        M.ignored += s.ignored;
        // The first run may continue the last column of the slab before.
        size_t skip = 0;
        const bool marker_first = !s.toggle.empty() && s.toggle[0].before == 0;
        if (open_column && !marker_first && !s.name.empty() && s.name[0] == last_column) {
            Slab& b = M.slabs.back();
            b.row.insert(b.row.end(), s.row.begin(), s.row.begin() + s.start[1]);
            b.lit.insert(b.lit.end(), s.lit.begin(), s.lit.begin() + s.start[1]);
            b.start.back() = uint32_t(b.row.size());
            if (b.row.size() > COUNT_LIMIT) throw Refuse("a column is too long");
            skip = 1;
        }
        const size_t base = M.cols.size() - skip;
        for (const Slab::Toggle& t : s.toggle) {
            if (t.on == integer) throw RefuseLine(t.line, t.on ? "a second INTORG marker" : "an INTEND marker without INTORG");
            integer = t.on;
            if (t.on) integer_from = base + t.before;
            else integers.push_back({integer_from, base + t.before});
        }
        if (!s.name.empty()) { last_column = s.name.back(); open_column = true; }
        if (!s.toggle.empty() && s.toggle.back().before == s.name.size()) open_column = false;
        if (s.name.size() == skip) return;
        for (size_t i = skip; i < s.name.size(); ++i) M.cols.add(s.name[i]);
        if (M.cols.size() > COUNT_LIMIT) throw Refuse("too many columns");
        if (skip) {
            const uint32_t cut = s.start[1];
            s.row.erase(s.row.begin(), s.row.begin() + cut);
            s.lit.erase(s.lit.begin(), s.lit.begin() + cut);
            s.start.erase(s.start.begin());
            for (uint32_t& v : s.start) v -= cut;
        }
        s.first = base + skip;
        s.row.shrink_to_fit();
        s.lit.shrink_to_fit();
        s.text.reset();
        s.name = {};
        s.word = {};
        s.toggle = {};
        M.slabs.push_back(std::move(s));
    }
    // Order, repeated entries, zeros.
    void tidy(Slab& s, Print& print, uint64_t (&count)[4]) {
        std::vector<std::pair<uint32_t, uint32_t>> col;
        uint32_t w = 0;
        for (size_t c = 0; c < s.columns(); ++c) {
            const uint32_t a = s.start[c], e = s.start[c + 1];
            bool ordered = true;
            for (uint32_t i = a + 1; i < e && ordered; ++i) ordered = s.row[i - 1] < s.row[i];
            if (!ordered) {
                col.clear();
                for (uint32_t i = a; i < e; ++i) col.emplace_back(s.row[i], s.lit[i]);
                std::stable_sort(col.begin(), col.end(), [](auto& x, auto& y) { return x.first < y.first; });
                for (uint32_t i = a; i < e; ++i) std::tie(s.row[i], s.lit[i]) = col[i - a];
            }
            s.start[c] = w;
            for (uint32_t i = a; i < e;) {
                uint32_t k = i + 1, l = s.lit[i];
                while (k < e && s.row[k] == s.row[i]) ++k;
                if (k > i + 1) {
                    const Str where = s.row[i] == COST ? "the objective" : "row " + str(M.row_name(s.row[i]));
                    if (dialect.strict(Dialect::DUP)) throw Refuse("column " + str(M.cols[s.first + c]) + " has more than one entry in " + where + " (dialect key dup)");
                    count[0] += k - i - 1;
                    if (summing) {
                        std::lock_guard<std::mutex> hold(literal_lock);
                        Frac t;
                        for (uint32_t x = i; x < k; ++x) t += M.lits[s.lit[x]].value();
                        M.lits.push_back(literal(shortest(t)));
                        l = uint32_t(M.lits.size() - 1);
                    }
                }
                const uint32_t row = s.row[i];
                const uint64_t rest = row_lit_rest(l);
                i = k;
                if (!rest && zero(l)) { count[1] += row != COST; continue; }
                if (row == COST) { print.add(mark(2, 0, s.first + c, M.maximise ? MERSENNE - rest : rest)); ++count[3]; }
                else { print.add(mark(1, row, s.first + c, rest)); ++count[2]; }
                s.row[w] = row;
                s.lit[w++] = l;
            }
        }
        s.start.back() = w;
        s.row.resize(w);
        s.lit.resize(w);
    }
    // std::deque keeps references valid while another thread appends, but its index does not. The lock is needed only for dup=sum.
    uint64_t row_lit_rest(uint32_t l) { const auto hold = guard(); return M.lits[l].rest; }
    bool zero(uint32_t l) { const auto hold = guard(); return M.lits[l].num == 0; }
    std::unique_lock<std::mutex> guard() {
        return summing ? std::unique_lock<std::mutex>(literal_lock) : std::unique_lock<std::mutex>();
    }
    void end_columns() {
        for (; !pending.empty(); pending.pop_front()) merge(pending.front().get());
        if (integer) integers.push_back({integer_from, M.cols.size()});
        const uint32_t twice = M.cols.build(threads);
        if (twice != NOBODY) throw Refuse("column " + str(M.cols[twice]) + " is split into separate blocks");
        std::vector<Slab*> list;
        for (Slab& s : M.slabs) list.push_back(&s);
        std::atomic<size_t> next{0};
        std::vector<Print> print(threads);
        std::vector<std::array<uint64_t, 4>> count(threads);
        workers(threads, [&](unsigned t) {
            uint64_t c[4] = {};
            for (size_t i; (i = next++) < list.size();) tidy(*list[i], print[t], c);
            for (int k = 0; k < 4; ++k) count[t][size_t(k)] = c[k];
        });
        for (unsigned t = 0; t < threads; ++t) {
            M.print.add(print[t].v);
            M.repeats += count[t][0]; M.zeros += count[t][1]; M.nnz += count[t][2]; M.cost_nnz += count[t][3];
        }
        const size_t n = M.cols.size();
        M.flags.assign(n, 0);
        M.low.assign(n, 0);
        M.up.assign(n, 0);
        for (auto [a, b] : integers) for (size_t j = a; j < b; ++j) M.flags[j] |= Model::INT;
    }

    // ---------------------------------------------------------------- the other sections

    void row(const Record& r) {
        if (r.type.size() != 1 || !strchr("NLGEnlge", r.type[0])) throw Refuse("'" + str(r.type) + "' is not a row type");
        if (r.owner.empty()) throw Refuse("the row name is missing");
        M.rows.add(r.owner);
        if (M.rows.size() > COUNT_LIMIT) throw Refuse("too many rows");
        const char t = char(toupper(r.type[0]));
        if (t != 'N') {
            M.kind.push_back(t);
            return;
        }
        const bool take = M.objective.empty() && (M.objective_wanted.empty() || M.objective_wanted == r.owner);
        if (take) M.objective = r.owner;
        else if (dialect.strict(Dialect::NROWS)) throw Refuse("N row " + str(r.owner) + " is not the objective (dialect key nrows)");
        M.ignored_rows += !take;
        M.n_rows.push_back(uint32_t(M.rows.size() - 1));
        if (take) M.cost_row = M.n_rows.back();
    }
    bool wanted_set(int which, View set) {
        if (!set_name[which]) set_name[which] = str(set);
        if (*set_name[which] == set) return true;
        if (dialect.strict(Dialect::SETS)) throw Refuse("set '" + str(set) + "' follows set '" + *set_name[which] + "' (dialect key sets)");
        ++M.skipped;
        return false;
    }
    void refuse_name(View note) const {                      // both registers have their index from the end of COLUMNS on
        if (!note.empty() && (M.rows.find(note) != NOBODY || M.cols.find(note) != NOBODY)) throw Refuse("'" + str(note) + "' may be a comment or a declared name");
    }
    void side(const Record& r, bool ranges) {
        refuse_name(r.note);
        const bool take = wanted_set(ranges, r.owner);
        for (int k = 0; k < r.pairs; ++k) {
            const uint32_t id = M.rows.find(r.name[k]);
            if (id == NOBODY) throw Refuse("row " + str(r.name[k]) + " does not exist");
            const uint32_t l = intern(r.number[k]);
            const Literal& v = M.lits[l];
            refuse_word(v);
            const uint32_t i = M.meaning(id);
            if (i == COST || i == IGNORED) {
                if (v.word) throw Refuse("an N row cannot have an infinite value");
                if (ranges && v.num != 0) throw Refuse("a RANGES value on an N row");
                if (ranges || i == IGNORED || !take) continue;
                if (M.offset) throw Refuse("the objective has two RHS values");
                M.offset = l;
                continue;
            }
            M.infinite_n += v.inf != 0;
            if (!take) continue;
            uint32_t& cell = (ranges ? M.range : M.rhs)[i];
            if (cell) throw Refuse("row " + str(r.name[k]) + " has two values in this section");
            cell = l + 1;
            ++(ranges ? M.range_n : M.rhs_n);
        }
    }
    static void refuse_word(const Literal& v) { if (v.word && !inf_by_size) throw Refuse("an infinite value (dialect inf=never)"); }
    void bound(const Record& r) {
        static const std::map<View, int> types = {{"LO", 1}, {"UP", 2}, {"FX", 3}, {"LI", 1 | 16}, {"UI", 2 | 16}, {"MI", 1 | 4}, {"PL", 2 | 8}, {"FR", 3 | 12}, {"BV", 3 | 16}};
        const auto t = types.find(r.type);
        if (t == types.end()) throw Refuse("bound type " + str(r.type) + " is not part of an LP");
        refuse_name(r.note);
        const bool take = wanted_set(2, r.owner);
        const uint32_t j = M.cols.find(r.name[0]);
        if (j == NOBODY) throw Refuse("column " + str(r.name[0]) + " does not exist");
        int set = t->second;
        uint32_t lo = 0, hi = 0;
        if (needs_value(r.type)) {
            const uint32_t l = intern(r.number[0]);
            const Literal& v = M.lits[l];
            refuse_word(v);
            if (v.inf) {
                if (set == 3 || v.inf != ((set & 1) ? -1 : 1)) throw Refuse("column " + str(r.name[0]) + " gets the wrong infinity");
                set |= v.inf < 0 ? 4 : 8;
                ++M.infinite_n;
            }
            lo = hi = l;
        } else if (!r.number[0].empty() && literal(r.number[0]).word) throw Refuse("this bound type takes no infinite value");
        else if (r.type == "BV") { lo = intern("0"); hi = intern("1"); }
        if (!take) return;
        ++M.bound_n;
        uint8_t& f = M.flags[j];
        if (f & set & 3) throw Refuse("column " + str(r.name[0]) + " has two records for one side");
        f = uint8_t(f | set);
        if (set & 1) M.low[j] = lo;
        if (set & 2) M.up[j] = hi;
    }

    // ---------------------------------------------------------------- sections

    void data(const std::shared_ptr<const Str>& text, size_t from, size_t to, uint64_t line) {
        if (part == Part::columns) {
            pending.push_back(std::async(std::launch::async, &Reader::tokenise, this, text, from, to, line));
            if (pending.size() >= threads) { merge(pending.front().get()); pending.pop_front(); }
            return;
        }
        try {
            while (from < to) {
                size_t nl = text->find('\n', from);
                if (nl == Str::npos || nl > to) nl = to;
                View l(text->data() + from, nl - from);
                from = nl + 1;
                ++line;
                if (!l.empty() && l.back() == '\r') l.remove_suffix(1);
                const size_t word = l.find_first_not_of(" \t");
                if (word == View::npos || l[0] == '*') continue;
                if (awaiting != Part::none) { answer(l); continue; }
                switch (part) {
                    case Part::rows: row(parse_line(l, part)); break;
                    case Part::rhs: side(parse_line(l, part), false); break;
                    case Part::ranges: side(parse_line(l, part), true); break;
                    case Part::bounds: bound(parse_line(l, part)); break;
                    default: throw Refuse("a data line where no section takes data");
                }
            }
        } catch (const RefuseLine&) { throw; } catch (const Refuse& e) { throw RefuseLine(line, e.what()); }
    }
    static Str capitals(View v) { Str s(v); for (char& c : s) c = char(toupper(uint8_t(c))); return s; }
    void answer(View line) {                                 // the value of OBJSENSE or OBJNAME
        const Words w = split(line);
        refuse_control(w, w.n);
        if (w.n != 1) throw Refuse("one word was expected");
        if (awaiting == Part::objname) M.objective_wanted = w.w[0];
        else sense(w.w[0]);
        awaiting = Part::none;
    }
    void sense(View word) {
        const Str s = capitals(word);
        if (s == "MAX" || s == "MAXIMIZE" || s == "MAXIMISE") M.maximise = true;
        else if (s != "MIN" && s != "MINIMIZE" && s != "MINIMISE") throw Refuse("objective sense '" + str(word) + "' is unknown");
    }
    void header(View line) {
        if (awaiting != Part::none) { answer(line); return; }
        if (line.substr(0, 4) == "NAME" && (line.size() == 4 || line[4] == ' ' || line[4] == '\t')) {
            if (title || seen[int(Part::rows)]) throw Refuse("NAME is repeated or out of order");
            title = true;
            return;
        }
        const Words w = split(line);
        const Str s = capitals(w.w[0]);
        static const std::map<Str, Part> sections = {{"OBJSENSE", Part::sense}, {"OBJNAME", Part::objname}, {"ROWS", Part::rows}, {"COLUMNS", Part::columns},
                                                     {"RHS", Part::rhs}, {"RANGES", Part::ranges}, {"BOUNDS", Part::bounds}, {"ENDATA", Part::end}};
        const auto it = sections.find(s);
        if (it == sections.end()) throw Refuse("section " + s + " is unknown or not part of an LP");
        const Part p = it->second;
        int n = w.n;
        if (n > 2 && (w.w[2][0] == '$' || w.w[2][0] == '*')) { refuse_note(line, w.w[2]); n = 2; }
        refuse_control(w, n);
        const bool valued = p == Part::sense || p == Part::objname;
        if (n > (valued ? 2 : 1)) throw Refuse("extra words after " + s + ", or a data line without a leading blank");
        if (seen[int(p)]) throw Refuse("section " + s + " occurs twice");
        const bool order = p == Part::rows || (p == Part::sense ? !seen[int(Part::columns)] : p == Part::objname ? !seen[int(Part::rows)] : p == Part::columns ? seen[int(Part::rows)] : seen[int(Part::columns)]);
        if (!order) throw Refuse("section " + s + " is out of order");
        if (part == Part::columns) end_columns();
        seen[int(p)] = true;
        part = p;
        if (valued) {
            if (n == 1) awaiting = p;
            else if (p == Part::sense) sense(w.w[1]);
            else M.objective_wanted = w.w[1];
        }
        if (p == Part::columns) {
            if (!M.objective_wanted.empty() && M.objective.empty()) throw Refuse("the N row " + M.objective_wanted + " of OBJNAME does not exist");
            const uint32_t twice = M.rows.build(threads);
            if (twice != NOBODY) throw Refuse("row " + str(M.rows[twice]) + " is declared twice");
            M.rhs.assign(M.m(), 0);
        }
        if (p == Part::ranges) M.range.assign(M.m(), 0);
    }

public:
    Reader(Model& model, unsigned count) : M(model), threads(count) {}

    Str read(const Str& path) {                              // returns the digest of the file
        Source in(path);
        constexpr size_t PIECE = 3 << 20;
        Str carry;
        uint64_t line = 0;                                   // lines before `begin`
        for (bool more = true; more;) {
            auto text = std::make_shared<Str>();
            text->swap(carry);
            text->reserve(text->size() + PIECE);
            more = in.append(*text, PIECE);
            size_t stop = text->size();
            if (more) {
                const size_t nl = text->rfind('\n');
                if (nl == Str::npos) { carry.swap(*text); continue; }
                stop = nl + 1;
                carry.assign(*text, stop, Str::npos);
            }
            const std::shared_ptr<const Str> t = text;
            size_t begin = 0, at = 0;
            uint64_t begin_line = line;
            while (at < stop && part != Part::end) {
                size_t nl = t->find('\n', at);
                if (nl == Str::npos || nl >= stop) nl = stop;
                const char c = (*t)[at];
                ++line;
                if (c != ' ' && c != '\t' && c != '*' && c != '\n' && c != '\r') {
                    if (at > begin) data(t, begin, at, begin_line);
                    View l(t->data() + at, nl - at);
                    if (!l.empty() && l.back() == '\r') l.remove_suffix(1);
                    try { header(l); } catch (const RefuseLine&) { throw; } catch (const Refuse& e) { throw RefuseLine(line, e.what()); }
                    begin = nl + 1;
                    begin_line = line;
                }
                at = nl + 1;
            }
            if (part != Part::end) { if (stop > begin) data(t, begin, stop, begin_line); }
            else if (at < stop) M.after = M.after || t->find_first_not_of(" \t\r\n", at) != Str::npos;
        }
        M.lines = line;
        if (part != Part::end) throw RefuseLine(line, "ENDATA is missing");
        M.rows.forget_index();
        M.cols.forget_index();
        return in.digest();
    }
};

// Sides as literals: the finite side is base, plus or minus the size of range when `range` is set.
struct Side { bool finite = false; const Literal* base = nullptr; const Literal* range = nullptr; };
struct RowSides { Side lo, hi; };
RowSides row_sides(const Model& M, size_t i) {
    static const Literal zero;
    const char k = M.kind[i];
    const Literal& b = M.rhs[i] ? M.lits[M.rhs[i] - 1] : zero;
    const Literal* r = !M.range.empty() && M.range[i] ? &M.lits[M.range[i] - 1] : nullptr;
    const auto refuse = [&](const char* why) { return Refuse("row " + str(M.row_name(i)) + ": " + why); };
    RowSides s;
    if (b.inf) {
        if (r) throw refuse("a range on an infinite right-hand side");
        if ((k == 'L' && b.inf > 0) || (k == 'G' && b.inf < 0)) return s;
        throw refuse("this right-hand side leaves no feasible activity");
    }
    if (k != 'L') s.lo = {true, &b, nullptr};
    if (k != 'G') s.hi = {true, &b, nullptr};
    if (r) {
        const bool below = k == 'L' || (k == 'E' && (r->word ? r->inf < 0 : r->num < 0));
        Side& open = below ? s.lo : s.hi;
        open = r->inf ? Side{} : Side{true, &b, r};
    }
    return s;
}
std::optional<Frac> side_value(const Side& s, bool lower) {
    if (!s.finite) return {};
    Frac v = s.base->value();
    if (s.range) { const Frac r = abs(s.range->value()); if (lower) v -= r; else v += r; }
    return v;
}
struct ColSides { const Literal *lo, *hi; };                 // null: infinite
ColSides col_sides(const Model& M, size_t j) {
    static const Literal zero, one = [] { Literal l; l.num = 1; l.rest = 1; return l; }();
    const uint8_t f = M.flags[j];
    ColSides s;
    s.lo = f & Model::LOW_INF ? nullptr : f & Model::LOW ? &M.lits[M.low[j]] : &zero;
    s.hi = f & Model::UP_INF || !(f & Model::UP) ? nullptr : &M.lits[M.up[j]];
    if (!(f & Model::LOW) && s.hi && s.hi->num < 0) {
        const Str rule = dialect.get(Dialect::NEGUP);
        if (rule == "reject") throw Refuse("column " + str(M.cols[j]) + " has upper bound < 0 and no lower bound record (dialect key negup)");
        if (rule == "minf") s.lo = nullptr;
    }
    if ((f & Model::INT) && !(f & 3)) {
        const Str rule = dialect.get(Dialect::INTDEF);
        if (rule == "reject") throw Refuse("integer column " + str(M.cols[j]) + " has no bound record (dialect key intdef)");
        if (rule == "one") s.hi = &one;
    }
    return s;
}

// ================================================================ prices

// An array that grows with realloc, which moves pages instead of copying them. So the peak memory is the final size.
class Limbs {
    mp_limb_t* at_ = nullptr;
    size_t size_ = 0, room_ = 0;

public:
    Limbs() = default;
    Limbs(const Limbs&) = delete;
    Limbs(Limbs&& o) noexcept : at_(std::exchange(o.at_, nullptr)), size_(std::exchange(o.size_, 0)), room_(std::exchange(o.room_, 0)) {}
    ~Limbs() { free(at_); }
    void append(const mp_limb_t* p, size_t n) {
        if (size_ + n > room_) {
            room_ = std::max(2 * room_, size_ + n + 16);
            at_ = static_cast<mp_limb_t*>(realloc(at_, room_ * sizeof(mp_limb_t)));
            if (!at_) throw std::bad_alloc();
        }
        if (n) memcpy(at_ + size_, p, n * sizeof(mp_limb_t));
        size_ += n;
    }
    size_t size() const { return size_; }
    const mp_limb_t* data() const { return at_; }
};

// Values packed into one array of limbs: a head limb, the numerator, the denominator. The head holds the signed limb count of
// the numerator in its low half. Its high half holds e when the denominator is 2^e, else GENERAL | limb count.
class Prices {
    static constexpr uint32_t GENERAL = 0x80000000u;
    Limbs limb_;
    std::vector<uint32_t> of_;                               // row -> position of the head limb + 1, or 0

    static uint32_t pack(Limbs& to, const Big& num, const Big& den) {      // reduced, den > 0. Returns the position + 1
        if (to.size() > COUNT_LIMIT) throw Refuse("the prices take more than 32 GiB");
        const uint32_t at = uint32_t(to.size() + 1);
        const int32_t size = int32_t(mpz_size(num.get_mpz_t())) * sgn(num);
        const mp_bitcnt_t low = mpz_scan1(den.get_mpz_t(), 0);
        const bool power = low < GENERAL && low + 1 == mpz_sizeinbase(den.get_mpz_t(), 2);
        const mp_limb_t head = mp_limb_t(power ? uint32_t(low) : GENERAL | uint32_t(mpz_size(den.get_mpz_t()))) << 32 | uint32_t(size);
        to.append(&head, 1);
        const auto put = [&](const Big& v) { to.append(mpz_limbs_read(v.get_mpz_t()), mpz_size(v.get_mpz_t())); };
        put(num);
        if (!power) put(den);
        return at;
    }
    static void binary64(uint64_t bits, Big& m, long& e) {   // m * 2^e
        const uint64_t field = bits >> 52 & 2047;
        uint64_t f = bits & 0xfffffffffffffu;
        if (field) f += uint64_t(1) << 52;
        e = long(field ? field : 1) - 1075;
        mpz_import(m.get_mpz_t(), 1, 1, 8, 0, 0, &f);
        if (bits >> 63) m = -m;
    }
    static Str words(const Str& path, std::vector<std::pair<Str, Str>>& files) {
        Source in(path, Content::binary);
        const Str s = in.rest();
        files.emplace_back(path, in.digest());
        if (s.size() % 8) throw Refuse(path + ": not a whole number of binary64 values");
        for (size_t i = 0; i < s.size(); i += 8) if ((uint8_t(s[i + 7]) & 0x7f) == 0x7f && (uint8_t(s[i + 6]) & 0xf0) == 0xf0) throw Refuse(path + ": holds an infinity or a NaN");
        return s;
    }
    static uint64_t word(const Str& s, size_t i) { uint64_t v; memcpy(&v, s.data() + 8 * i, 8); return v; }
    static Frac parse(View text) {                           // [-]digits[/digits]
        const size_t bar = text.find('/');
        View num = text.substr(0, bar), den = bar == View::npos ? View("1") : text.substr(bar + 1);
        const View body = !num.empty() && num[0] == '-' ? num.substr(1) : num;
        if (body.empty() || den.empty() || body.find_first_not_of("0123456789") != View::npos || den.find_first_not_of("0123456789") != View::npos)
            throw Refuse("'" + str(text.substr(0, 60)) + "' is not num/den");
        Frac f{Big(str(num), 10), Big(str(den), 10)};
        if (f.get_den() == 0) throw Refuse("a denominator is 0");
        f.canonicalize();
        return f;
    }
    static size_t index(View text, size_t limit) {
        if (text.empty() || text.size() > 10 || text.find_first_not_of("0123456789") != View::npos) throw Refuse("'" + str(text.substr(0, 60)) + "' is not an index");
        const size_t v = std::stoull(str(text));
        if (v >= limit) throw Refuse("index " + str(text) + " is out of range");
        return v;
    }
    // Calls f(words) for each line of a text file. Returns the digest of the file.
    template <class F> static Str each_line(const Str& path, F f) {
        Source in(path);
        Str text;
        size_t at = 0;
        uint64_t line = 0;
        for (bool more = true; more;) {
            text.erase(0, at);
            at = 0;
            more = in.append(text, size_t(1) << 22);
            for (size_t nl; (nl = text.find('\n', at)) != Str::npos; at = nl + 1) {
                ++line;
                try { f(split(View(text).substr(at, nl - at))); }
                catch (const Refuse& e) { throw Refuse(path + ": line " + std::to_string(line) + ": " + e.what()); }
            }
        }
        if (at != text.size()) throw Refuse(path + ": the last line is not complete");
        return in.digest();
    }

public:
    std::vector<std::pair<Str, Str>> files;
    uint64_t overrides = 0, nonzero = 0;
    bool pairs = false;

    void load(const Str& path, Str tail, Str delta, size_t m) {
        if (tail.empty() && delta.empty()) neighbours(path, tail, delta);
        const Str a = words(path, files);
        if (a.size() / 8 != m) throw Refuse(path + ": " + std::to_string(a.size() / 8) + " values, and the model has " + std::to_string(m) + " rows");
        Str b;
        if (!tail.empty()) { b = words(tail, files); pairs = true; if (b.size() != a.size()) throw Refuse(tail + ": wrong length"); }
        of_.assign(m, 0);
        Big x, y;
        for (size_t i = 0; i < m; ++i) {
            const uint64_t u = word(a, i), v = b.empty() ? 0 : word(b, i);
            if (!(u << 1) && !(v << 1)) continue;
            long e, g;
            binary64(u, x, e);
            if (v << 1) {
                binary64(v, y, g);
                if (e > g) { x <<= unsigned(e - g); e = g; }
                else y <<= unsigned(g - e);
                x += y;
            }
            if (x == 0) continue;
            const long z = long(mpz_scan1(x.get_mpz_t(), 0));
            x >>= unsigned(z);
            e += z;
            if (e > 0) { x <<= unsigned(e); e = 0; }
            of_[i] = pack(limb_, x, Big(1) << unsigned(-e));
        }
        if (delta.empty()) { count(); return; }
        std::vector<bool> given(m);
        Str sum = each_line(delta, [&](const Words& w) {
            refuse_control(w, w.n);
            if (w.n != 2) throw Refuse("two fields were expected");
            const size_t i = index(w.w[0], m);
            if (given[i]) throw Refuse("row " + str(w.w[0]) + " occurs twice");
            given[i] = true;
            ++overrides;
            const Frac f = parse(w.w[1]);
            of_[i] = f == 0 ? 0 : pack(limb_, f.get_num(), f.get_den());
        });
        files.emplace_back(delta, std::move(sum));
        count();
    }
    struct Lines {                                           // one piece of a dictionary file
        Limbs limb;
        std::vector<uint32_t> value;                         // positions of the P lines
        size_t first = 0;                                    // index of the first P line
        std::vector<std::pair<uint32_t, uint32_t>> row;      // R lines
        uint64_t count = 0;
    };
    static Lines dictionary_lines(const std::shared_ptr<const Str> text, size_t m) {
        Lines o;
        for (size_t at = 0; at < text->size(); ++o.count) {
            const size_t nl = text->find('\n', at);
            const Words w = split(View(*text).substr(at, nl - at));
            at = nl + 1;
            try {
                refuse_control(w, w.n);
                if (w.n != 3 || w.w[0].size() != 1) throw Refuse("three fields were expected");
                if (w.w[0] == "P") {
                    const size_t k = index(w.w[1], COUNT_LIMIT);
                    if (o.value.empty()) o.first = k;
                    if (k != o.first + o.value.size()) throw Refuse("the P lines do not count 0, 1, 2, ...");
                    const Frac f = parse(w.w[2]);
                    o.value.push_back(pack(o.limb, f.get_num(), f.get_den()));
                } else if (w.w[0] == "R") o.row.emplace_back(uint32_t(index(w.w[1], m)), uint32_t(index(w.w[2], COUNT_LIMIT)));
                else throw Refuse("a line starts with neither P nor R");
            } catch (const Refuse& e) { throw Refuse("+" + std::to_string(o.count + 1) + " lines: " + e.what()); }
        }
        return o;
    }
    void load_dictionary(const Str& path, size_t m, unsigned threads) {
        of_.assign(m, 0);
        std::vector<uint32_t> value;
        uint64_t line = 0;
        std::deque<std::future<Lines>> pending;
        const auto merge = [&] {
            const Lines p = pending.front().get();
            pending.pop_front();
            if (!p.value.empty() && p.first != value.size()) throw Refuse("the P lines do not count 0, 1, 2, ...");
            if (limb_.size() + p.limb.size() > COUNT_LIMIT) throw Refuse("the prices take more than 32 GiB");
            for (uint32_t v : p.value) value.push_back(v + uint32_t(limb_.size()));
            limb_.append(p.limb.data(), p.limb.size());
            for (auto [i, k] : p.row) { if (of_[i]) throw Refuse("row " + std::to_string(i) + " has two prices"); of_[i] = k + 1; }
            line += p.count;
        };
        Source in(path);
        Str carry;
        try {
            for (bool more = true; more;) {
                auto text = std::make_shared<Str>();
                text->swap(carry);
                more = in.append(*text, size_t(1) << 21);
                const size_t nl = text->rfind('\n') + 1;     // 0 when there is none
                carry = text->substr(nl);
                text->resize(nl);
                pending.push_back(std::async(std::launch::async, dictionary_lines, std::shared_ptr<const Str>(text), m));
                if (pending.size() >= threads) merge();
            }
            while (!pending.empty()) merge();
        } catch (const Refuse& e) { throw Refuse(path + ": after line " + std::to_string(line) + ": " + e.what()); }
        if (!carry.empty()) throw Refuse(path + ": the last line is not complete");
        files.emplace_back(path, in.digest());
        for (uint32_t& v : of_) {
            if (!v) continue;
            if (v > value.size()) throw Refuse(path + ": an R line names the price " + std::to_string(v - 1) + ", which does not exist");
            v = value[v - 1];
            if (!sign(v)) v = 0;
        }
        count();
    }
    void count() { for (uint32_t v : of_) nonzero += v != 0; }
    static void neighbours(const Str& path, Str& tail, Str& delta) {      // NAME.tail.f64 and NAME.delta belong to NAME.f64
        const size_t dot = path.rfind(".f64");
        if (dot == Str::npos) return;
        const Str after = path.substr(dot + 4);
        if (!after.empty() && after != ".gz" && after != ".bz2" && after != ".zst") return;
        for (auto [kind, out] : {std::pair<const char*, Str*>{".tail.f64", &tail}, {".delta", &delta}})
            for (const char* zip : {"", ".gz", ".bz2", ".zst"}) {
                const Str candidate = path.substr(0, dot) + kind + zip;
                if (access(candidate.c_str(), F_OK)) continue;
                if (!out->empty()) throw Refuse(*out + " and " + candidate + " both exist");
                *out = candidate;
            }
    }

    uint32_t of(size_t row) const { return of_[row]; }
    int sign(uint32_t v) const { const int32_t s = int32_t(uint32_t(limb_.data()[v - 1])); return (s > 0) - (s < 0); }
    // sum += factor * price * literal, factor = +1 or -1
    void add_product(Sum& sum, uint32_t v, const Literal& l, bool minus, Big& t) const {
        const mp_limb_t* p = limb_.data() + v;
        const int32_t size = int32_t(uint32_t(p[-1]));
        const uint32_t low = uint32_t(p[-1] >> 32);
        mpz_t num;
        mpz_mul(t.get_mpz_t(), mpz_roinit_n(num, p, size), l.num.get_mpz_t());
        if (minus) mpz_neg(t.get_mpz_t(), t.get_mpz_t());
        if (!(low & GENERAL)) { sum.add(t, low + l.scale, l.scale); return; }
        Frac f;
        mpz_t den;
        mpz_roinit_n(den, p + std::abs(size), long(low & ~GENERAL));
        mpz_mul(f.get_den_mpz_t(), den, pow5(l.scale).get_mpz_t());
        f.get_den() <<= l.scale;
        f.get_num() = t;
        f.canonicalize();
        sum.rest.add(std::move(f));
    }
};

// ================================================================ evaluation

struct Outcome {
    Sum rows, cols, norm;                                    // sum y_i side_i, sum r_j side_j, sum |y_i|
    uint64_t row_bad = 0, col_bad = 0, reduced = 0, paid = 0;
    size_t first_row = SIZE_MAX, first_col = SIZE_MAX;
};

Outcome evaluate(const Model& M, const Prices& y, bool farkas, unsigned threads) {
    std::vector<Outcome> part(threads);
    std::vector<const Slab*> slabs;
    for (const Slab& s : M.slabs) slabs.push_back(&s);
    std::atomic<size_t> next{0};
    constexpr size_t STEP = 1 << 16;
    std::atomic<size_t> next_row{0};
    static const Literal unit = [] { Literal l; l.num = 1; return l; }();
    workers(threads, [&](unsigned t) {
        Outcome& o = part[t];
        Big x;
        for (size_t a; (a = next_row.fetch_add(STEP)) < M.m();)
            for (size_t i = a; i < std::min(a + STEP, M.m()); ++i) {
                const uint32_t v = y.of(i);
                if (!v) continue;
                const bool positive = y.sign(v) > 0;
                const RowSides r = row_sides(M, i);
                const Side& s = positive ? r.lo : r.hi;
                y.add_product(o.norm, v, unit, !positive, x);
                if (!s.finite) { ++o.row_bad; o.first_row = std::min(o.first_row, i); continue; }
                y.add_product(o.rows, v, *s.base, false, x);
                if (s.range) y.add_product(o.rows, v, *s.range, positive == (s.range->num > 0), x);     // lower side: base - |range|, upper: base + |range|
            }
        Sum r;
        for (size_t k; (k = next++) < slabs.size();) {
            const Slab& s = *slabs[k];
            for (size_t c = 0; c < s.columns(); ++c) {
                r.clear();
                for (uint32_t e = s.start[c]; e < s.start[c + 1]; ++e) {
                    const Literal& l = M.lits[s.lit[e]];
                    if (s.row[e] == COST) {
                        if (farkas) continue;
                        x = M.maximise ? Big(-l.num) : l.num;
                        r.add(x, l.scale, l.scale);
                    } else if (const uint32_t v = y.of(s.row[e])) y.add_product(r, v, l, true, x);
                }
                const bool plain = r.rest.empty();
                const Frac f = plain ? Frac() : r.total();
                const int sign = plain ? sgn(r.n) : sgn(f);
                if (!sign) continue;
                ++o.reduced;
                const size_t j = s.first + c;
                const ColSides b = col_sides(M, j);
                const Literal* side = sign > 0 ? b.lo : b.hi;
                if (!side) { ++o.col_bad; o.first_col = std::min(o.first_col, j); continue; }
                if (side->num == 0) continue;
                ++o.paid;
                if (plain) { x = r.n * side->num; o.cols.add(x, r.p + side->scale, r.q + side->scale); }
                else o.cols.rest.add(f * side->value());
            }
        }
    });
    Outcome all;
    for (const Outcome& o : part) {
        all.rows.add(o.rows); all.cols.add(o.cols); all.norm.add(o.norm);
        all.row_bad += o.row_bad; all.col_bad += o.col_bad; all.reduced += o.reduced; all.paid += o.paid;
        all.first_row = std::min(all.first_row, o.first_row);
        all.first_col = std::min(all.first_col, o.first_col);
    }
    return all;
}

// Fingerprint of the sides, the dialect rules on every column, and the search for an empty box.
struct Survey { Print print; uint64_t integer = 0, free = 0; size_t empty = SIZE_MAX; };
Survey survey(const Model& M, unsigned threads) {
    std::vector<Survey> part(threads);
    workers(threads, [&](unsigned t) {
        Survey& s = part[t];
        const auto side = [&](uint64_t tag, size_t i, size_t j, bool finite, uint64_t rest) { s.print.add(finite ? rest ? mark(tag, i, j, rest) : 0 : mark(tag + 16, i, j, 1)); };
        for (size_t i = M.m() * t / threads; i < M.m() * (t + 1) / threads; ++i) {
            const RowSides r = row_sides(M, i);
            side(3, i, 0, r.lo.finite, !r.lo.finite ? 0 : r.lo.range ? reduce(*side_value(r.lo, true)) : r.lo.base->rest);
            side(4, i, 0, r.hi.finite, !r.hi.finite ? 0 : r.hi.range ? reduce(*side_value(r.hi, false)) : r.hi.base->rest);
        }
        for (size_t j = M.n() * t / threads; j < M.n() * (t + 1) / threads; ++j) {
            const ColSides c = col_sides(M, j);
            side(5, 0, j, c.lo, c.lo ? c.lo->rest : 0);
            side(6, 0, j, c.hi, c.hi ? c.hi->rest : 0);
            s.integer += (M.flags[j] & Model::INT) != 0;
            s.free += !c.lo && !c.hi;
            if (c.lo && c.hi && c.lo != c.hi && s.empty == SIZE_MAX && c.lo->value() > c.hi->value()) s.empty = j;
        }
    });
    Survey all;
    for (const Survey& s : part) { all.print.add(s.print.v); all.integer += s.integer; all.free += s.free; all.empty = std::min(all.empty, s.empty); }
    return all;
}

void dump(const Model& M, const Survey& s, const Frac& offset, const Str& path, const Str& rows_path) {
    std::ofstream out(path, std::ios::binary);
    out << "excert-model 1\ndialect";
    for (int k = 0; k < Dialect::KEYS; ++k) out << ' ' << Dialect::name[k] << '=' << dialect.get(k);
    out << '\n';
    std::vector<bool> keep(M.m(), rows_path.empty()), touched(M.n(), rows_path.empty());
    if (!rows_path.empty()) {
        std::istringstream in(Source(rows_path).rest());
        size_t count = 0;
        for (Str w; std::getline(in, w); ++count) {
            if (w.empty() || w.size() > 10 || w.find_first_not_of("0123456789") != Str::npos || std::stoull(w) >= M.m() || keep[std::stoull(w)]) throw Refuse(rows_path + ": '" + w + "' is not a new row index");
            keep[std::stoull(w)] = true;
        }
        out << "subset " << count << '\n';
    }
    std::vector<Str> shown(M.lits.size());
    const auto show = [&](uint32_t l) -> const Str& { if (shown[l].empty()) shown[l] = shortest(M.lits[l].value()); return shown[l]; };
    for (const Slab& b : M.slabs)
        for (size_t c = 0; c < b.columns(); ++c) {
            const size_t j = b.first + c;
            for (uint32_t e = b.start[c]; e < b.start[c + 1] && !touched[j]; ++e) touched[j] = b.row[e] != COST && keep[b.row[e]];
            if (!touched[j]) continue;
            uint32_t e = b.start[c + 1];
            if (e > b.start[c] && b.row[e - 1] == COST) out << "c " << j << ' ' << (M.maximise ? shortest(-M.lits[b.lit[e - 1]].value()) : show(b.lit[e - 1])) << '\n';
            for (e = b.start[c]; e < b.start[c + 1]; ++e)
                if (b.row[e] != COST && keep[b.row[e]]) out << "a " << j << ' ' << b.row[e] << ' ' << show(b.lit[e]) << '\n';
        }
    const auto side = [](const std::optional<Frac>& v, const char* none) { return v ? shortest(*v) : Str(none); };
    for (size_t i = 0; i < M.m(); ++i) {
        if (!keep[i]) continue;
        const RowSides r = row_sides(M, i);
        out << "r " << i << ' ' << side(side_value(r.lo, true), "-inf") << ' ' << side(side_value(r.hi, false), "inf") << '\n';
    }
    for (size_t j = 0; j < M.n(); ++j) {
        if (!touched[j]) continue;
        const ColSides c = col_sides(M, j);
        out << "b " << j << ' ' << (c.lo ? shortest(c.lo->value()) : "-inf") << ' ' << (c.hi ? shortest(c.hi->value()) : "inf") << '\n';
    }
    out << "o " << shortest(offset) << "\ns " << (M.maximise ? "max" : "min") << "\ni " << s.integer << "\nn " << M.m() << ' ' << M.n() << ' ' << M.nnz << "\nend\n";
    out.close();
    if (!out) throw Refuse("cannot write " + path);
}

// ================================================================ report

Str json_string(View s) {
    std::ostringstream o;
    o << '"';
    for (char c : s) {
        if (c == '"' || c == '\\') o << '\\' << c;
        else if (uint8_t(c) >= 32 && uint8_t(c) < 127) o << c;
        else { static const char* hex = "0123456789abcdef"; o << "\\u00" << hex[uint8_t(c) >> 4] << hex[uint8_t(c) & 15]; }
    }
    o << '"';
    return o.str();
}
Str places18(const Frac& f, bool up) {
    Big ten18("1000000000000000000"), v = f.get_num() * ten18, w;
    (up ? mpz_cdiv_q : mpz_fdiv_q)(w.get_mpz_t(), v.get_mpz_t(), f.get_den_mpz_t());
    const Big a = abs(w), whole = a / ten18, part = a % ten18;
    const Str p = part.get_str();
    return (w < 0 ? "-" : "") + whole.get_str() + "." + Str(18 - p.size(), '0') + p;
}
Str json_number(const Frac& f) {
    return "{\"exact\": \"" + f.get_num().get_str() + "/" + f.get_den().get_str() + "\", \"down18\": \"" + places18(f, false) + "\", \"up18\": \"" + places18(f, true) + "\"}";
}
class Json {                                                 // ordered object
    std::ostringstream o_;
    bool first_ = true;
    int depth_;

public:
    explicit Json(int depth = 1) : depth_(depth) {}
    Json& raw(const Str& key, const Str& v) {
        o_ << (first_ ? "" : ",") << '\n' << Str(size_t(2 * depth_), ' ') << json_string(key) << ": " << v;
        first_ = false;
        return *this;
    }
    Json& text(const Str& key, View v) { return raw(key, json_string(v)); }
    Json& num(const Str& key, uint64_t v) { return raw(key, std::to_string(v)); }
    Json& flag(const Str& key, bool v) { return raw(key, v ? "true" : "false"); }
    Json& exact(const Str& key, const Frac& v) { return raw(key, json_number(v)); }
    Str close() const { return "{" + o_.str() + "\n" + Str(size_t(2 * depth_ - 2), ' ') + "}"; }
};
long peak_mib() {
    std::ifstream in("/proc/self/status");
    for (Str l; std::getline(in, l);) if (l.compare(0, 6, "VmHWM:") == 0) return std::stol(l.substr(6)) / 1024;
    return -1;
}
Frac number(const Str& s) {
    const size_t bar = s.find('/');
    if (bar == Str::npos) {
        const Literal l = literal(s);
        if (l.word) throw Refuse("'" + s + "' is not finite");
        return l.value();
    }
    const Literal a = literal(s.substr(0, bar)), b = literal(s.substr(bar + 1));
    if (a.word || b.word || b.num <= 0) throw Refuse("'" + s.substr(0, 60) + "' is not a rational number");
    return a.value() / b.value();
}

struct Options {
    Str model, prices, tail, delta, dictionary, json, dump, dump_rows;
    std::vector<Str> expect;
    Frac eps;
    bool farkas = false, empty_box = false, parse_only = false;
    unsigned threads = 8;
};

int run(const Options& o) {
    const auto t0 = std::chrono::steady_clock::now();
    const auto clock = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
    inf_by_size = dialect.get(Dialect::INF) == "1e20";
    Model M;
    const Str sha = Reader(M, o.threads).read(o.model);
    const Survey s = survey(M, o.threads);
    Frac offset;
    if (M.offset) { offset = -M.lits[*M.offset].value(); if (M.maximise) offset = -offset; }
    M.print.add(s.print.v);
    if (offset != 0) M.print.add(mark(7, 0, 0, reduce(offset)));
    std::ostringstream hex;
    hex << std::hex;
    hex.width(16);
    hex.fill('0');
    hex << M.print.v;
    if (!o.dump.empty()) dump(M, s, offset, o.dump, o.dump_rows);
    const double read_s = clock();

    std::map<Str, Str> texts = {{"fingerprint", hex.str()}, {"sha256", sha}, {"dims", std::to_string(M.m()) + "," + std::to_string(M.n()) + "," + std::to_string(M.nnz)}};
    std::map<Str, Frac> values;
    Json out, model(2), dial(2);
    model.text("file", o.model).text("sha256", texts["sha256"]).text("sense", M.maximise ? "max" : "min").num("rows", M.m()).num("cols", M.n()).num("nnz", M.nnz).text("fingerprint", hex.str())
        .text("objective", M.objective).num("cost_nnz", M.cost_nnz).exact("offset", offset).num("lines", M.lines).num("stored_entries", M.stored).num("explicit_zeros", M.zeros).num("merged_duplicates", M.repeats)
        .num("rhs_records", M.rhs_n).num("range_records", M.range_n).num("bound_records", M.bound_n).num("dropped_n_rows", M.ignored_rows).num("dropped_entries", M.ignored)
        .num("skipped_set_records", M.skipped).num("infinite_by_magnitude_or_text", M.infinite_n).num("integer_columns", s.integer).num("free_columns", s.free).num("distinct_literals", M.lits.size()).flag("relaxation", s.integer != 0).flag("text_after_endata", M.after);
    for (int k = 0; k < Dialect::KEYS; ++k) dial.text(Dialect::name[k], dialect.get(k));

    Str status = "PARSED", claim = "the file is an LP under this dialect";
    bool good = true;
    std::vector<std::pair<Str, Str>> extra;
    if (o.empty_box) {
        status = "INFEASIBLE_BOUNDS";
        claim = "a column has its lower bound above its upper bound, so no plan exists for any row widening";
        good = s.empty != SIZE_MAX;
        if (good) {
            const ColSides c = col_sides(M, s.empty);
            Json b(2);
            b.num("index", s.empty).text("name", M.cols[s.empty]).exact("lower", c.lo->value()).exact("upper", c.hi->value());
            extra.emplace_back("empty_column", b.close());
        }
    } else if (!o.parse_only) {
        Prices y;
        if (o.dictionary.empty()) y.load(o.prices, o.tail, o.delta, M.m());
        else y.load_dictionary(o.dictionary, M.m(), o.threads);
        const double load_s = clock();
        const Outcome r = evaluate(M, y, o.farkas, o.threads);
        std::cerr << "read " << read_s << " s, prices " << load_s - read_s << " s, evaluation " << clock() - load_s << " s\n";
        const Frac rows = r.rows.total(), cols = r.cols.total(), norm = r.norm.total();
        Json files(3), w(2);
        Str list = "[";
        for (const auto& [f, h] : y.files) texts["files"] += (texts["files"].empty() ? "" : ",") + h;
        for (const auto& [f, h] : y.files) list += (list.size() > 1 ? ", " : "") + ("{\"file\": " + json_string(f) + ", \"sha256\": \"" + h + "\"}");
        w.raw("files", list + "]").num("nonzero", y.nonzero).num("rational_overrides", y.overrides).flag("two_doubles", y.pairs);
        w.num("row_sign_failures", r.row_bad).num("column_sign_failures", r.col_bad);
        if (r.row_bad) w.raw("first_bad_row", "{\"index\": " + std::to_string(r.first_row) + ", \"name\": " + json_string(M.row_name(r.first_row)) + "}");
        if (r.col_bad) w.raw("first_bad_column", "{\"index\": " + std::to_string(r.first_col) + ", \"name\": " + json_string(M.cols[r.first_col]) + "}");
        w.num("nonzero_reduced_costs", r.reduced).num("paid_at_nonzero_bound", r.paid).exact("norm1", norm);
        values["norm1"] = norm;
        const bool finite = !r.row_bad && !r.col_bad;
        good = finite;
        std::cout << "row / column sign failures : " << r.row_bad << " / " << r.col_bad << "\n||y||_1, 18 dp             : " << places18(norm, false) << " / " << places18(norm, true) << "\n";
        if (o.farkas) {
            const Frac upper = -cols, gap = rows - upper;
            status = "INFEASIBLE";
            claim = "no plan exists when every row side moves outward by less than eps_min";
            good = finite && gap > 0;
            if (finite) {
                w.exact("row_lower", rows).exact("col_upper", upper).exact("gap", gap);
                values["row_lower"] = rows;
                values["col_upper"] = upper;
                if (norm != 0) {
                    const Frac eps = gap / norm;
                    w.exact("eps_min", eps);
                    values["eps_min"] = eps;
                    std::cout << "eps_min, 18 dp             : " << places18(eps, false) << " / " << places18(eps, true) << "\n";
                }
            }
        } else {
            status = "LOWER_BOUND";
            claim = "every plan in F(eps) costs at least D_eps";
            if (finite) {
                const Frac d0 = offset + rows + cols, de = d0 - o.eps * norm;
                w.exact("row_part", rows).exact("column_part", cols).exact("D0", d0).exact("D_eps", de);
                if (M.maximise) w.exact("D_eps_in_file_sense", -de);
                values["D0"] = d0;
                values["D_eps"] = de;
                values["row_part"] = rows;
                values["column_part"] = cols;
                std::cout << "D_0,   18 dp               : " << places18(d0, false) << " / " << places18(d0, true) << "\nD_eps, 18 dp               : " << places18(de, false) << " / " << places18(de, true) << "\n";
            } else w.text("D0", "-inf").text("D_eps", "-inf");
        }
        extra.emplace_back(o.farkas ? "ray" : "prices", w.close());
    }
    Str missed;
    for (const Str& e : o.expect) {
        const size_t eq = e.find('=');
        const Str key = e.substr(0, eq);
        Str want = eq == Str::npos ? "" : e.substr(eq + 1);
        if (want.compare(0, 1, "@") == 0) { want = Source(want.substr(1)).rest(); want.erase(want.find_last_not_of(" \t\r\n") + 1); }
        const bool known = texts.count(key) || values.count(key) || (!good && (key == "D0" || key == "D_eps" || key == "eps_min" || key == "row_lower" || key == "col_upper" || key == "row_part" || key == "column_part"));
        if (!known) throw Refuse("--expect " + key + ": this run has no such value");
        const bool same = texts.count(key) ? texts[key] == want : values.count(key) && values[key] == number(want);
        if (!same) missed += (missed.empty() ? "" : ", ") + json_string(key);
    }
    const bool valid = good && missed.empty();
    out.text("program", "verify_dual_mps").text("status", valid ? status : "FAILED").flag("valid", valid).text("claim", valid ? claim : "none").raw("model", model.close()).raw("dialect", dial.close());
    for (const auto& [k, v] : extra) out.raw(k, v);
    out.exact("eps", o.eps).num("claims_checked", o.expect.size()).raw("claims_missed", "[" + missed + "]");
    std::ostringstream secs;
    secs.precision(3);
    secs << std::fixed << clock();
    out.raw("seconds", secs.str()).num("peak_rss_mib", uint64_t(peak_mib())).num("threads", o.threads);
    if (!o.json.empty()) { std::ofstream f(o.json); f << out.close() << '\n'; f.close(); if (!f) throw Refuse("cannot write " + o.json); }
    std::cout << "model rows cols nnz        : " << M.m() << ' ' << M.n() << ' ' << M.nnz << "   fingerprint " << hex.str() << '\n';
    if (!missed.empty()) std::cout << "claims missed              : " << missed << '\n';
    std::cout << "seconds / peak RSS         : " << secs.str() << " / " << peak_mib() << " MiB\nVERDICT                    : " << (valid ? status + ": " + claim : Str("FAILED")) << std::endl;
    return valid ? 0 : 1;
}

Options parse_options(int argc, char** argv, Str& json) {
    Options o;
    std::vector<Str> plain;
    for (int i = 1; i + 1 < argc; ++i) if (Str(argv[i]) == "--json") json = argv[i + 1];
    const std::map<Str, Str*> with_text = {{"--tail", &o.tail}, {"--delta", &o.delta}, {"--prices-dict", &o.dictionary}, {"--json", &o.json}, {"--dump", &o.dump}, {"--dump-rows", &o.dump_rows}};
    const std::map<Str, bool*> with_flag = {{"--farkas", &o.farkas}, {"--empty-box", &o.empty_box}, {"--parse-only", &o.parse_only}};
    for (int i = 1; i < argc; ++i) {
        const Str a = argv[i];
        const auto value = [&]() -> Str { if (++i >= argc) throw Refuse(a + " needs a value"); return argv[i]; };
        if (const auto t = with_text.find(a); t != with_text.end()) *t->second = value();
        else if (const auto f = with_flag.find(a); f != with_flag.end()) *f->second = true;
        else if (a == "--dialect") dialect.set(value());
        else if (a == "--expect") o.expect.push_back(value());
        else if (a == "--eps") { o.eps = number(value()); if (o.eps < 0) throw Refuse("--eps is negative"); }
        else if (a == "--threads") { const Frac t = number(value()); if (t.get_den() != 1 || t < 1 || t > 999) throw Refuse("--threads needs a count from 1 to 999"); o.threads = unsigned(t.get_num().get_ui()); }
        else if (a.compare(0, 1, "-") == 0) throw Refuse("unknown option " + a);
        else plain.push_back(a);
    }
    const bool witness = !o.empty_box && !o.parse_only;
    if (plain.empty() || plain.size() != (witness && o.dictionary.empty() ? 2u : 1u) || (o.empty_box && o.parse_only) || (!witness && (o.farkas || !o.dictionary.empty())))
        throw Refuse("usage: verify_dual_mps MODEL (PRICES.f64 | --prices-dict F) [--farkas] | MODEL --empty-box | MODEL --parse-only   (options: see the source header)");
    if (!o.dictionary.empty() && !(o.tail + o.delta).empty()) throw Refuse("--tail and --delta belong to a .f64 file");
    if (o.farkas && o.eps != 0) throw Refuse("--eps has no meaning with --farkas: the program computes eps_min");
    if (o.dump.empty() && !o.dump_rows.empty()) throw Refuse("--dump-rows needs --dump");
    o.model = plain[0];
    if (plain.size() == 2) o.prices = plain[1];
    return o;
}
}  // namespace

int main(int argc, char** argv) {
    signal(SIGPIPE, SIG_IGN);                                // a decompressor that stops shows in its exit code
    Str json, why;
    uint64_t line = 0;
    try {
        mallopt(M_MMAP_THRESHOLD, 1 << 17);                  // large blocks go back to the system when they are freed
        const Options o = parse_options(argc, argv, json);
        const int code = run(o);
        std::cout.flush();
        _exit(code);                                         // skips the release of gigabytes of small blocks
    } catch (const RefuseLine& e) { why = e.what(); line = e.line; }
    catch (const Refuse& e) { why = e.what(); }
    catch (const std::exception& e) { why = Str("internal error: ") + e.what(); }
    std::cerr << "REJECTED: " << (line ? "line " + std::to_string(line) + ": " : Str()) << why << std::endl;
    if (!json.empty()) {
        Json j;
        j.text("program", "verify_dual_mps").text("status", "REJECTED").flag("valid", false).num("line", line).text("reason", why);
        std::ofstream(json) << j.close() << '\n';
    }
    _exit(2);
}
