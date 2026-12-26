// verify_primal_mps: exact check of a plan, or of a plan plus a recession ray, against the decimal text of an MPS file.
//
//   verify_primal_mps MODEL PLAN.f64 [--tail F] [--delta F] [--eps E]              plan inside every bound, rows within E
//   verify_primal_mps MODEL PLAN.f64 --unbounded RAY.f64 [--ray-tail F] [--ray-delta F]   the same, plus a ray with cost < 0
//   verify_primal_mps MODEL --ray-only RAY.f64                                      ray only: the dual has no solution
//   verify_primal_mps MODEL --parse-only                                            read, count, fingerprint
//   common: [--dialect KEY=VALUE]... [--expect KEY=VALUE|KEY=@FILE]... [--json F] [--dump F [--dump-rows F]] [--threads N]
//
// Exit 0: every check passed. Exit 1: a check failed. Exit 2: input or usage rejected.
// One pass. Columns stream through the program, the matrix is never stored. No floating-point operation takes part in any
// check: binary64 witness entries are decoded from their bits. This file shares no code with the lifter or with
// verify_dual_mps.cpp. The rules for the MPS text are in SPEC.md.
#include <gmpxx.h>

#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

using std::string;
using std::string_view;
using u32 = uint32_t;
using u64 = uint64_t;

// ---------------------------------------------------------------- rejection

struct Rejected { u64 line; string why; };          // line 0: not about a line of the model
struct Bad { string why; };                         // about the line at hand. The caller adds its number

string json_path;
string quoted(string_view s) {
    string out = "\"";
    char hex[8];
    for (unsigned char c : s) {
        if (c == '"' || c == '\\') { out += '\\'; out += char(c); }
        else if (c < 0x20 || c > 0x7e) { snprintf(hex, sizeof hex, "\\u%04x", c); out += hex; }
        else out += char(c);
    }
    return out + '"';
}
void write_text(const string& path, const string& text) {
    FILE* f = fopen(path.c_str(), "wb");
    if (!f || fwrite(text.data(), 1, text.size(), f) != text.size() || fclose(f)) { fprintf(stderr, "cannot write %s\n", path.c_str()); _exit(2); }
}
[[noreturn]] void stop(const Rejected& r) {
    static std::mutex once;
    once.lock();                                    // never released: one message, then the process ends
    if (r.line) fprintf(stderr, "REJECTED: line %llu: %s\n", (unsigned long long)r.line, r.why.c_str());
    else fprintf(stderr, "REJECTED: %s\n", r.why.c_str());
    if (!json_path.empty())
        write_text(json_path, "{\n  \"program\": \"verify_primal_mps\",\n  \"status\": \"REJECTED\",\n  \"valid\": false,\n  \"line\": " +
                                  std::to_string(r.line) + ",\n  \"reason\": " + quoted(r.why) + "\n}\n");
    _exit(2);
}

// ---------------------------------------------------------------- SHA-256 (FIPS 180-4)

class Sha256 {
    static constexpr u32 K[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
        0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
        0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
        0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
        0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
        0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
    u32 h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    unsigned char block[64];
    u64 total = 0;
    static u32 rot(u32 x, int n) { return x >> n | x << (32 - n); }
    void compress(const unsigned char* p) {
        u32 w[64], s[8];
        for (int i = 0; i < 16; ++i, p += 4) w[i] = u32(p[0]) << 24 | u32(p[1]) << 16 | u32(p[2]) << 8 | p[3];
        for (int i = 16; i < 64; ++i)
            w[i] = w[i - 16] + (rot(w[i - 15], 7) ^ rot(w[i - 15], 18) ^ w[i - 15] >> 3) + w[i - 7] + (rot(w[i - 2], 17) ^ rot(w[i - 2], 19) ^ w[i - 2] >> 10);
        memcpy(s, h, sizeof s);
        for (int i = 0; i < 64; ++i) {
            const u32 a = s[0], e = s[4];
            const u32 one = s[7] + (rot(e, 6) ^ rot(e, 11) ^ rot(e, 25)) + ((e & s[5]) ^ (~e & s[6])) + K[i] + w[i];
            const u32 two = (rot(a, 2) ^ rot(a, 13) ^ rot(a, 22)) + ((a & s[1]) ^ (a & s[2]) ^ (s[1] & s[2]));
            memmove(s + 1, s, 7 * sizeof *s);
            s[4] += one;
            s[0] = one + two;
        }
        for (int i = 0; i < 8; ++i) h[i] += s[i];
    }

public:
    void add(const char* data, size_t n) {
        const unsigned char* p = reinterpret_cast<const unsigned char*>(data);
        const size_t have = total % 64;
        total += n;
        if (have) {
            const size_t take = std::min(n, 64 - have);
            memcpy(block + have, p, take);
            if (have + take < 64) return;
            compress(block);
            p += take;
            n -= take;
        }
        for (; n >= 64; p += 64, n -= 64) compress(p);
        memcpy(block, p, n);
    }
    string hex() {
        const u64 bits = total * 8;
        char tail[72] = {char(0x80)}, out[65];
        const size_t pad = (total % 64 < 56 ? 56 : 120) - total % 64;
        for (int i = 0; i < 8; ++i) tail[pad + size_t(i)] = char(bits >> (56 - 8 * i));
        add(tail, pad + 8);
        for (int i = 0; i < 8; ++i) snprintf(out + 8 * i, 9, "%08x", h[i]);
        return out;
    }
};

// ---------------------------------------------------------------- bytes of a file, through an external decompressor

// The file is opened once and read once. A thread reads its raw bytes, adds them to the SHA-256, and passes the same bytes on:
// to the decompressor, or to read() if the file is not compressed. So the digest belongs to the bytes that the parser saw, also
// if the file changes during the run, and a pipe can take the place of a file.
class Input {
    int raw = -1, fd = -1;
    pid_t child = 0;
    string name, tool = "none", first;
    Sha256 hash;
    bool raw_error = false, ended = false;
    std::thread pump;

    void feed(int to) {
        string b = first;
        for (;;) {
            hash.add(b.data(), b.size());
            for (size_t done = 0; done < b.size() && to >= 0;) {
                const ssize_t w = write(to, b.data() + done, b.size() - done);
                if (w < 0 && errno == EINTR) continue;
                if (w < 0) { close(to); to = -1; break; }   // the reader stopped. Its exit code tells why. The digest still needs the rest
                done += size_t(w);
            }
            b.resize(1 << 20);
            ssize_t r;
            do r = ::read(raw, &b[0], b.size()); while (r < 0 && errno == EINTR);
            raw_error = r < 0;
            if (r <= 0) break;
            b.resize(size_t(r));
        }
        if (to >= 0) close(to);
    }

public:
    // Text files are recognised by their magic bytes. Binary files are not: any two bytes can start a binary64 value, so there
    // the end of the file name decides.
    explicit Input(const string& path, bool binary = false) : name(path) {
        raw = open(path.c_str(), O_RDONLY | O_CLOEXEC);
        struct stat st;
        if (raw < 0 || fstat(raw, &st) || !(S_ISREG(st.st_mode) || S_ISFIFO(st.st_mode))) throw Rejected{0, path + ": cannot open as a file or a pipe"};
        while (first.size() < 4) {
            char b[4];
            const ssize_t r = ::read(raw, b, 4 - first.size());
            if (r < 0 && errno == EINTR) continue;
            if (r < 0) throw Rejected{0, path + ": read error"};
            if (r == 0) break;
            first.append(b, size_t(r));
        }
        const auto starts = [&](const char* s) { return first.compare(0, strlen(s), s) == 0; };
        const char* run = nullptr;
        if (binary) {
            const string end = path.substr(path.rfind('.') == string::npos ? path.size() : path.rfind('.'));
            run = end == ".gz" ? "gzip" : end == ".bz2" ? "bzip2" : end == ".zst" ? "zstd" : nullptr;
        }
        else run = starts("\x1f\x8b") ? "gzip" : starts("BZh") ? "bzip2" : starts("\x28\xb5\x2f\xfd") ? "zstd" : nullptr;
        int in[2], out[2];
        if (pipe2(in, O_CLOEXEC) || (run && pipe2(out, O_CLOEXEC))) throw Rejected{0, "pipe failed"};
        fcntl(in[1], F_SETPIPE_SZ, 1 << 20);
        fd = in[0];
        if (run) {
            tool = run;
            fcntl(out[1], F_SETPIPE_SZ, 1 << 20);
            child = fork();
            if (child < 0) throw Rejected{0, "fork failed"};
            if (!child) {
                dup2(in[0], 0);
                dup2(out[1], 1);
                signal(SIGPIPE, SIG_DFL);
                execlp(run, run, "-dc", (char*)nullptr);
                _exit(127);
            }
            close(in[0]);
            close(out[1]);
            fd = out[0];
        }
        pump = std::thread(&Input::feed, this, in[1]);
    }
    Input(const Input&) = delete;
    ~Input() {
        if (fd >= 0) close(fd);
        if (pump.joinable()) pump.join();
        if (raw >= 0) close(raw);
    }

    // Fills p with n bytes. A smaller count means the end of the file, and that the decompressor reported no error.
    size_t read(char* p, size_t n) {
        size_t have = 0;
        while (have < n && !ended) {
            const ssize_t r = ::read(fd, p + have, n - have);
            if (r < 0 && errno == EINTR) continue;
            if (r < 0) throw Rejected{0, name + ": read error"};
            if (r == 0) {
                int status = 0;
                if (child && (waitpid(child, &status, 0) != child || status)) throw Rejected{0, name + ": " + tool + " reports damaged or truncated data"};
                child = 0;
                pump.join();
                if (raw_error) throw Rejected{0, name + ": read error"};
                ended = true;
                break;
            }
            have += size_t(r);
        }
        return have;
    }
    // SHA-256 of the raw bytes. Reads what the parser left.
    string digest() {
        string rest(1 << 16, '\0');
        while (read(&rest[0], rest.size()) == rest.size()) {}
        return hash.hex();
    }
};
string read_all(const string& path, string* digest = nullptr) {
    Input in(path);
    string s;
    for (;;) {
        const size_t old = s.size();
        s.resize(old + (1 << 22));
        const size_t got = in.read(&s[old], 1 << 22);
        s.resize(old + got);
        if (got < (1 << 22)) break;
    }
    if (digest) *digest = in.digest();
    return s;
}

// ---------------------------------------------------------------- decimals: mantissa * 10^k

constexpr int32_t BIG = INT32_MIN;                  // the mantissa does not fit: m points to {mantissa, exponent}
constexpr int32_t TEXT_INF = INT32_MIN + 1;         // the text inf or infinity, m = +1 or -1
constexpr int MAX_EXP = 100000;
struct Long { mpz_class m; int32_t k; };
struct Dec {
    int64_t m = 0;
    int32_t k = 0;
    const Long& big() const { return *reinterpret_cast<const Long*>(m); }
    int sign() const { return k == BIG ? sgn(big().m) : (m > 0) - (m < 0); }
};

const mpz_class& ten(unsigned k) {
    static const std::vector<mpz_class> table = [] {
        std::vector<mpz_class> t(1, 1);
        for (int i = 0; i < 400; ++i) t.push_back(t.back() * 10);
        return t;
    }();
    if (k < table.size()) return table[k];
    thread_local mpz_class other;
    mpz_ui_pow_ui(other.get_mpz_t(), 10, k);
    return other;
}
void value(const Dec& d, mpq_class& q) {
    const int32_t k = d.k == BIG ? d.big().k : d.k;
    if (d.k == BIG) q.get_num() = d.big().m;
    else mpz_set_si(q.get_num_mpz_t(), d.m);
    if (k >= 0) {
        if (k) q.get_num() *= ten(unsigned(k));
        q.get_den() = 1;
    } else {
        q.get_den() = ten(unsigned(-k));
        q.canonicalize();
    }
}
mpq_class value(const Dec& d) { mpq_class q; value(d, q); return q; }

// [+-] digits [. digits] [(e|E|d|D) [+-] digits], at least one digit before the exponent.
bool parse_dec(string_view s, Dec& out) {
    const char *p = s.data(), *e = p + s.size();
    bool neg = false;
    if (p < e && (*p == '+' || *p == '-')) neg = *p++ == '-';
    if (p < e && (*p == 'i' || *p == 'I')) {
        string low(p, e);
        for (char& c : low) c = char(c | 0x20);
        if (low != "inf" && low != "infinity") return false;
        out.m = neg ? -1 : 1;
        out.k = TEXT_INF;
        return true;
    }
    const char* digits = p;
    u64 m = 0;
    int used = 0;                                   // significant digits held in m
    long frac = 0, count = 0;
    bool point = false, wide = false;
    for (; p < e; ++p) {
        const unsigned c = unsigned(*p) - '0';
        if (c <= 9) {
            ++count;
            frac += point;
            if (used == 18) wide = true;
            else { m = m * 10 + c; used += m != 0; }
        } else if (*p == '.' && !point) point = true;
        else break;
    }
    if (!count) return false;
    const char* last = p;
    long x = 0;
    int figures = 0;                                // digits of the exponent behind its leading zeros
    if (p < e) {
        if (*p != 'e' && *p != 'E' && *p != 'd' && *p != 'D') return false;
        ++p;
        bool down = false;
        if (p < e && (*p == '+' || *p == '-')) down = *p++ == '-';
        if (p == e) return false;
        for (; p < e; ++p) {
            const unsigned c = unsigned(*p) - '0';
            if (c > 9) return false;
            if ((figures += figures || c) > 9) return false;       // cut off, never saturated: a long fraction can cancel a long exponent
            x = x * 10 + long(c);
        }
        if (down) x = -x;
    }
    const long k = x - frac;
    if (k > MAX_EXP || k < -MAX_EXP) return false;
    if (!wide) {
        out.m = neg ? -int64_t(m) : int64_t(m);
        out.k = int32_t(k);
        return true;
    }
    Long* w = new Long{0, int32_t(k)};              // kept until the process ends
    u64 part = 0, scale = 1;
    auto flush = [&] { w->m *= mpz_class((unsigned long)scale); w->m += (unsigned long)part; part = 0; scale = 1; };
    for (const char* q = digits; q < last; ++q) {
        if (*q == '.') continue;
        part = part * 10 + u64(*q - '0');
        scale *= 10;
        if (scale == 1000000000000000000ull) flush();
    }
    flush();
    if (neg) w->m = -w->m;
    out.m = reinterpret_cast<int64_t>(w);
    out.k = BIG;
    return true;
}
Dec number(string_view s) {
    Dec d;
    if (!parse_dec(s, d)) throw Bad{"'" + string(s.substr(0, 80)) + "' is not a decimal number, or its exponent is outside -100000..100000"};
    if (d.k == TEXT_INF) throw Bad{"'" + string(s) + "' is not allowed here"};
    return d;
}
Dec negated(const Dec& d) {
    if (d.k == BIG) return {reinterpret_cast<int64_t>(new Long{-d.big().m, d.big().k}), BIG};
    return {-d.m, d.k};
}
// Canonical text: an integer without trailing zeros, then e and the exponent unless it is 0.
string canonical(mpz_class m, long k) {
    if (m == 0) return "0";
    string s = m.get_str();
    while (s.back() == '0') { s.pop_back(); ++k; }
    return k ? s + "e" + std::to_string(k) : s;
}
void print(const Dec& d, string& out) {
    if (d.k == BIG) { out += canonical(d.big().m, d.big().k); return; }
    int64_t m = d.m;
    long k = d.k;
    if (!m) { out += '0'; return; }
    while (m % 10 == 0) { m /= 10; ++k; }
    out += std::to_string(m);
    if (k) { out += 'e'; out += std::to_string(k); }
}
string print(const mpq_class& q) {                   // q has a denominator 2^a 5^b
    mpz_class d = q.get_den();
    unsigned long two = mpz_scan1(d.get_mpz_t(), 0);
    d >>= two;
    unsigned long five = mpz_remove(d.get_mpz_t(), d.get_mpz_t(), mpz_class(5).get_mpz_t());
    if (d != 1) throw Rejected{0, "internal error: a model value is not decimal"};
    const unsigned long k = std::max(two, five);
    return canonical(q.get_num() * ten(unsigned(k)) / q.get_den(), -long(k));
}

// ---------------------------------------------------------------- fingerprint modulo 2^61 - 1

constexpr u64 PRIME = (1ull << 61) - 1;
u64 mulmod(u64 a, u64 b) {
    const unsigned __int128 t = (unsigned __int128)a * b;
    const u64 r = u64(t & PRIME) + u64(t >> 61);
    return r >= PRIME ? r - PRIME : r;
}
u64 addmod(u64 a, u64 b) { const u64 r = a + b; return r >= PRIME ? r - PRIME : r; }
u64 power(u64 b, u64 e) { u64 r = 1; for (; e; e >>= 1, b = mulmod(b, b)) if (e & 1) r = mulmod(r, b); return r; }
u64 residue(const Dec& d) {
    static const auto table = [] {
        std::array<u64, 129> t{};
        const u64 inv = power(10, PRIME - 2);
        for (int i = 0; i <= 64; ++i) { t[size_t(64 + i)] = power(10, u64(i)); t[size_t(64 - i)] = power(inv, u64(i)); }
        return t;
    }();
    const int32_t k = d.k == BIG ? d.big().k : d.k;
    u64 m;
    if (d.k == BIG) m = mpz_fdiv_ui(d.big().m.get_mpz_t(), PRIME);
    else { const int64_t r = d.m % int64_t(PRIME); m = r < 0 ? u64(r + int64_t(PRIME)) : u64(r); }
    const u64 s = k >= -64 && k <= 64 ? table[size_t(k + 64)] : k > 0 ? power(10, u64(k)) : power(power(10, PRIME - 2), u64(-k));
    return mulmod(m, s);
}
u64 residue(const mpq_class& q) {
    return mulmod(mpz_fdiv_ui(q.get_num_mpz_t(), PRIME), power(mpz_fdiv_ui(q.get_den_mpz_t(), PRIME), PRIME - 2));
}
u64 mix(u64 v) {
    v += 0x9e3779b97f4a7c15ull;
    v = (v ^ (v >> 30)) * 0xbf58476d1ce4e5b9ull;
    v = (v ^ (v >> 27)) * 0x94d049bb133111ebull;
    return v ^ (v >> 31);
}
u64 record(u64 tag, u64 i, u64 j, u64 factor) { return mulmod(mix(mix(mix(tag) ^ i) ^ j) % PRIME, factor); }

// ---------------------------------------------------------------- dialect

struct Dialect {
    std::map<string, std::pair<string, std::vector<string>>> key = {
        {"format", {"free", {"free", "fixed"}}},   {"negup", {"reject", {"reject", "zero", "minf"}}},
        {"dup", {"reject", {"reject", "first", "sum"}}}, {"sets", {"reject", {"reject", "first"}}},
        {"nrows", {"drop", {"drop", "reject"}}},   {"intdef", {"reject", {"reject", "one", "inf"}}},
        {"inf", {"1e20", {"1e20", "never"}}}};
    void set(const string& text) {
        const size_t eq = text.find('=');
        const auto it = key.find(text.substr(0, eq));
        if (eq == string::npos || it == key.end()) throw Rejected{0, "unknown dialect key: " + text};
        const auto& allowed = it->second.second;
        if (std::find(allowed.begin(), allowed.end(), text.substr(eq + 1)) == allowed.end()) throw Rejected{0, "unknown dialect value: " + text};
        it->second.first = text.substr(eq + 1);
    }
    bool is(const char* k, const char* v) const { return key.at(k).first == v; }
    string line() const {
        string s = "dialect";
        for (const char* k : {"format", "negup", "dup", "sets", "nrows", "intdef", "inf"}) s += string(" ") + k + "=" + key.at(k).first;
        return s;
    }
};
Dialect dialect;
bool fixed_format, dup_reject, dup_first, inf_magnitude;    // the keys that inner loops read

// +1 or -1 when the literal stands for an infinite side, else 0.
int infinite(const Dec& d) {
    if (d.k == TEXT_INF) {
        if (!inf_magnitude) throw Bad{"the text inf, and the dialect says inf=never"};
        return int(d.m);
    }
    if (!inf_magnitude) return 0;
    if (d.k != BIG && d.k <= 1) return 0;            // at most 18 digits times 10
    static const mpq_class limit(ten(20));
    const mpq_class v = value(d);
    return v >= limit ? 1 : v <= -limit ? -1 : 0;
}

// ---------------------------------------------------------------- names: text in one array, open addressing

constexpr u32 NONE = UINT32_MAX;
struct Names {
    std::vector<char> text;
    std::vector<u64> end;                           // end[i]: end of name i in text
    std::vector<u32> cell;
    size_t size() const { return end.size(); }
    string_view operator[](size_t i) const { const u64 a = i ? end[i - 1] : 0; return {text.data() + a, size_t(end[i] - a)}; }
    void push(string_view s) { text.insert(text.end(), s.begin(), s.end()); end.push_back(text.size()); }
    static u64 hash(string_view s) {
        u64 h = s.size() * 0x9ddfea08eb382d69ull;
        const char* p = s.data();
        size_t n = s.size();
        for (; n >= 8; p += 8, n -= 8) { u64 w; memcpy(&w, p, 8); h = (h ^ w) * 0xff51afd7ed558ccdull; h ^= h >> 32; }
        u64 w = 0;
        if (n) memcpy(&w, p, n);
        h = (h ^ w) * 0xc4ceb9fe1a85ec53ull;
        return h ^ (h >> 29);
    }
    // Builds the table. Returns the index of a name that occurs earlier too, or NONE.
    u32 index(unsigned threads) {
        size_t cap = 16;
        while (cap < size() + size() / 2) cap *= 2;
        cell.assign(cap, NONE);
        std::atomic<u32> twice{NONE};
        std::vector<std::thread> pool;
        const size_t n = size();
        if (n < 100000) threads = 1;
        for (unsigned t = 0; t < threads; ++t)
            pool.emplace_back([&, t] {
                for (size_t i = n * t / threads; i < n * (t + 1) / threads; ++i) {
                    const string_view s = (*this)[i];
                    for (size_t c = hash(s) & (cap - 1);; c = (c + 1) & (cap - 1)) {
                        u32 seen = NONE;
                        if (__atomic_compare_exchange_n(&cell[c], &seen, u32(i), false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) break;
                        if ((*this)[seen] == s) { u32 old = twice; const u32 me = std::max(u32(i), seen); while (me < old && !twice.compare_exchange_weak(old, me)) {} break; }
                    }
                }
            });
        for (auto& th : pool) th.join();
        return twice;
    }
    u32 find(string_view s) const {
        if (cell.empty()) return NONE;
        for (size_t c = hash(s) & (cell.size() - 1); cell[c] != NONE; c = (c + 1) & (cell.size() - 1))
            if ((*this)[cell[c]] == s) return cell[c];
        return NONE;
    }
};

// ---------------------------------------------------------------- fields of a data line

enum Section { START, ROWS, COLUMNS, RHS, RANGES, BOUNDS, SENSE, OBJNAME, END };
struct Fields {
    string_view f[6];                               // type, set or column, row or column, number, row, number
    bool two = false;                               // f[4] and f[5] are present
    string_view comment;                            // first word of an inline comment
    bool marker = false;
};
bool blank(char c) { return c == ' ' || c == '\t'; }

bool no_value(string_view type) { return type == "FR" || type == "MI" || type == "PL" || type == "BV"; }

// Words of a free-format line. A word that starts an inline comment ends the list and is stored in `comment`.
int words(const char* p, const char* e, Section sec, string_view* t, string_view& comment) {
    int n = 0;
    for (;;) {
        while (p < e && blank(*p)) ++p;
        if (p == e) return n;
        const char* a = p;
        while (p < e && (unsigned char)*p > ' ') ++p;
        if (p < e && !blank(*p)) throw Bad{"control character in the line"};
        const string_view w(a, size_t(p - a));
        const bool dollar = *a == '$' && n >= (sec == ROWS || sec == BOUNDS ? 2 : 1);
        if (dollar || (*a == '*' && (sec == COLUMNS ? n == 3 || n == 5 : sec == BOUNDS ? n >= (no_value(t[0]) ? 2 : 3) : n >= 2))) {
            for (; p < e; ++p) if ((unsigned char)*p < ' ' && *p != '\t') throw Bad{"control character in an inline comment"};
            comment = w;
            return n;
        }
        if (n == 6) throw Bad{"too many fields"};
        t[n++] = w;
    }
}
Fields free_fields(const char* p, const char* e, Section sec) {
    Fields r;
    string_view t[6];
    const int n = words(p, e, sec, t, r.comment);
    auto bad = [&] { return Bad{"malformed record with " + std::to_string(n) + " fields"}; };
    if (sec == ROWS) {
        if (n != 2) throw bad();
        r.f[0] = t[0]; r.f[1] = t[1];
    } else if (sec == BOUNDS) {
        if (n < 2) throw bad();
        r.f[0] = t[0];
        if (no_value(t[0])) {
            if (n > 4) throw bad();
            if (n == 2) r.f[2] = t[1];
            else { r.f[1] = t[1]; r.f[2] = t[2]; }
            if (n == 4) r.f[3] = t[3];
        } else {
            if (n != 3 && n != 4) throw bad();
            if (n == 3) { r.f[2] = t[1]; r.f[3] = t[2]; }
            else { r.f[1] = t[1]; r.f[2] = t[2]; r.f[3] = t[3]; }
        }
    } else {
        const int set = n % 2;                      // an odd count starts with the column or the set name
        if (n < 2 || n > 5 || (sec == COLUMNS && !set)) throw bad();
        if (set) r.f[1] = t[0];
        if (sec == COLUMNS && n == 3 && t[1] == "'MARKER'") { r.marker = true; r.f[4] = t[2]; return r; }
        r.f[2] = t[set]; r.f[3] = t[set + 1];
        r.two = n >= 4;
        if (r.two) { r.f[4] = t[set + 2]; r.f[5] = t[set + 3]; }
    }
    return r;
}
// Fixed columns 2-3, 5-12, 15-22, 25-36, 40-47, 50-61. Everything else must be blank. A $ in column 15 or 40 starts a comment, and the
// field that it starts is kept: a declared name there is refused.
Fields fixed_fields(const char* p, const char* e, Section sec) {
    static constexpr int from[6] = {1, 4, 14, 24, 39, 49}, to[6] = {3, 12, 22, 36, 47, 61};
    Fields r;
    int len = int(std::min<ptrdiff_t>(e - p, 1 << 20));
    for (int i = 0; i < len; ++i) if ((unsigned char)p[i] < ' ') throw Bad{"control character in a fixed-format line"};
    for (int f : {2, 4}) {
        if (sec == ROWS || len <= from[f] || p[from[f]] != '$') continue;
        int z = std::min(len, to[f]);
        while (p[z - 1] == ' ') --z;
        r.comment = {p + from[f], size_t(z - from[f])};
        len = from[f];
    }
    int at = 0;
    for (int f = 0; f < 6; ++f) {
        for (; at < len && at < from[f]; ++at) if (p[at] != ' ') throw Bad{"text outside the fixed-format fields, at column " + std::to_string(at + 1)};
        int a = from[f], b = std::min(len, to[f]);
        at = to[f];
        if (a >= b) continue;
        while (b > a && p[b - 1] == ' ') --b;
        if (f == 0 || f == 3 || f == 5) while (a < b && p[a] == ' ') ++a;
        r.f[f] = {p + a, size_t(b - a)};
    }
    for (; at < len; ++at) if (p[at] != ' ') throw Bad{"text after column 61 of a fixed-format line"};
    if (sec == COLUMNS && r.f[2] == "'MARKER'") { r.marker = true; return r; }
    r.two = !r.f[4].empty() || !r.f[5].empty();
    if (sec == ROWS ? !(r.f[2].empty() && r.f[3].empty() && !r.two) : sec == BOUNDS ? r.two : !r.f[0].empty()) throw Bad{"unexpected fixed-format field"};
    return r;
}
Fields fields(const char* p, const char* e, Section sec) { return fixed_format ? fixed_fields(p, e, sec) : free_fields(p, e, sec); }

// ---------------------------------------------------------------- lines of the model, and blocks of whole columns

struct Entry { int64_t m; int32_t k; u32 row; };
struct Block {
    u64 line = 0;                                   // lines before the block
    string text;
    std::vector<Entry> entry;                       // nonzero, by column, increasing row
    std::vector<u32> stop;                          // stop[c]: end of column c in entry
    std::vector<Dec> cost;
    std::vector<char> names;
    std::vector<u32> name_end;
    std::vector<std::pair<u32, bool>> marks;        // integer flag from local column c on
    std::vector<u64> mark_line;
    u64 records = 0, zeros = 0, dropped = 0, merged = 0, cost_records = 0;
    bool failed = false;
    Rejected error;
};

class Text {
    static constexpr size_t CHUNK = 2 << 20;
    Input in;
    string buf;
    size_t pos = 0;
    bool eof = false;

    void more(string& s) {
        const size_t old = s.size();
        s.resize(old + CHUNK);
        const size_t got = in.read(&s[old], CHUNK);
        s.resize(old + got);
        eof = got < CHUNK;
    }
    static string_view key(const char* p, const char* e) {      // the column name, for a comparison with the line before
        if (fixed_format) return {std::min(p + 4, e), size_t(std::min<ptrdiff_t>(std::max<ptrdiff_t>(e - p - 4, 0), 8))};
        while (p < e && blank(*p)) ++p;
        const char* a = p;
        while (p < e && !blank(*p)) ++p;
        return {a, size_t(p - a)};
    }

public:
    u64 line = 0;
    explicit Text(const string& path) : in(path) {}
    string digest() { return in.digest(); }

    bool next(string_view& out) {
        size_t from = pos;
        for (;;) {
            const char* nl = from < buf.size() ? static_cast<const char*>(memchr(buf.data() + from, '\n', buf.size() - from)) : nullptr;
            if (nl) {
                out = {buf.data() + pos, size_t(nl - buf.data()) - pos};
                pos = size_t(nl - buf.data()) + 1;
                break;
            }
            if (eof) {
                if (pos == buf.size()) return false;
                out = {buf.data() + pos, buf.size() - pos};
                pos = buf.size();
                break;
            }
            from = buf.size() - pos;
            buf.erase(0, pos);
            pos = 0;
            more(buf);
        }
        ++line;
        if (!out.empty() && out.back() == '\r') out.remove_suffix(1);
        return true;
    }
    // Moves whole columns into b. Returns false when a section line follows them.
    bool columns(Block& b) {
        b.line = line;
        b.text.assign(buf, pos, string::npos);
        buf.clear();
        pos = 0;
        size_t scan = 0;                            // every line before scan is complete and is not a section line
        bool need = b.text.size() < CHUNK;
        for (;; need = true) {
            if (need && !eof) more(b.text);
            string& t = b.text;
            while (scan < t.size()) {
                const char c = t[scan];
                if (c != ' ' && c != '\t' && c != '*' && c != '\n' && c != '\r') { buf.assign(t, scan, string::npos); t.resize(scan); return false; }
                const char* nl = static_cast<const char*>(memchr(&t[scan], '\n', t.size() - scan));
                if (!nl) break;
                scan = size_t(nl - t.data()) + 1;
                ++line;
            }
            if (eof) throw Rejected{line, "the file ends before ENDATA"};
            // Cut before the last data line whose column differs from the data line before it.
            size_t cut = 0, end = scan, later = 0;
            string_view name;
            u64 lines_after = 0, count = 0;
            while (end) {
                const char* nl = end > 1 ? static_cast<const char*>(memrchr(t.data(), '\n', end - 1)) : nullptr;
                const size_t a = nl ? size_t(nl - t.data()) + 1 : 0;
                ++count;
                size_t s = end - 1;
                if (s > a && t[s - 1] == '\r') --s;
                const string_view k = key(t.data() + a, t.data() + s);
                if (t[a] != '*' && !k.empty()) {
                    if (later && k != name) { cut = later; break; }
                    name = k;
                    later = a;
                    lines_after = count;
                }
                end = a;
            }
            if (cut) {
                buf.assign(t, cut, string::npos);
                t.resize(cut);
                line -= lines_after;
                return true;
            }
        }
    }
};

// ---------------------------------------------------------------- witness vectors

// value = binary64 + optional second binary64, or the rational that replaces it
struct Vector {
    string label;
    std::vector<std::pair<string, string>> files;   // path, sha256
    std::vector<u64> base, tail;
    std::vector<u32> at;
    std::vector<mpq_class> exact;

    std::vector<u64> doubles(const string& path) {
        Input in(path, true);
        std::vector<u64> v;
        struct stat st;
        if (!stat(path.c_str(), &st)) v.reserve(size_t(st.st_size) / 8 + 1);
        for (size_t have = 0;;) {
            const size_t room = std::max<size_t>(size_t(1) << 17, v.capacity() - have);
            v.resize(have + room);
            const size_t got = in.read(reinterpret_cast<char*>(v.data() + have), room * 8);
            if (got < room * 8) {
                if (got % 8) throw Rejected{0, path + ": the length is not a multiple of 8 bytes"};
                v.resize(have + got / 8);
                v.shrink_to_fit();
                break;
            }
            have += room;
        }
        files.push_back({path, in.digest()});
        for (u64 b : v) if ((b >> 52 & 0x7ff) == 0x7ff) throw Rejected{0, path + ": holds an infinity or a NaN"};
        return v;
    }
    static void decode(u64 bits, mpq_class& q) {
        u64 m = bits & ((1ull << 52) - 1);
        int e = int(bits >> 52 & 0x7ff);
        if (e) m |= 1ull << 52;
        else e = 1;
        e -= 1075;
        if (!m) { q = 0; return; }
        const int z = __builtin_ctzll(m);
        m >>= z;
        e += z;
        mpz_set_ui(q.get_num_mpz_t(), m);
        q.get_den() = 1;
        if (e > 0) q.get_num() <<= unsigned(e);
        else q.get_den() <<= unsigned(-e);
        if (bits >> 63) mpz_neg(q.get_num_mpz_t(), q.get_num_mpz_t());
    }
    void load(const string& path, string second, string delta) {
        static const std::array<const char*, 4> zip = {"", ".gz", ".bz2", ".zst"};
        if (second.empty() && delta.empty())        // files next to NAME.f64 belong to it
            for (const char* z : zip) {
                const string end = string(".f64") + z;
                if (path.size() <= end.size() || path.compare(path.size() - end.size(), end.size(), end)) continue;
                const string stem = path.substr(0, path.size() - end.size());
                for (const char* y : zip) {
                    if (!access((stem + ".tail.f64" + y).c_str(), F_OK)) { if (!second.empty()) throw Rejected{0, stem + ": more than one tail file"}; second = stem + ".tail.f64" + y; }
                    if (!access((stem + ".delta" + y).c_str(), F_OK)) { if (!delta.empty()) throw Rejected{0, stem + ": more than one delta file"}; delta = stem + ".delta" + y; }
                }
            }
        base = doubles(path);
        if (!second.empty()) {
            tail = doubles(second);
            if (tail.size() != base.size()) throw Rejected{0, second + ": length differs from " + path};
        }
        if (delta.empty()) return;
        string sum;
        const string s = read_all(delta, &sum);
        files.push_back({delta, sum});
        u64 row = 0;
        if (!s.empty() && s.back() != '\n') throw Rejected{0, delta + ": the last line is not complete"};
        for (size_t a = 0; a < s.size();) {
            const size_t b = s.find('\n', a);
            ++row;
            const string line = s.substr(a, b - a);
            a = b + 1;
            const size_t gap = line.find(' ');
            auto digits = [](const string& t) { return !t.empty() && t.find_first_not_of("0123456789") == string::npos; };
            const Rejected bad{0, delta + ": line " + std::to_string(row) + " is not '<index> <num>/<den>' with an index of the vector"};
            if (gap == string::npos || !digits(line.substr(0, gap)) || gap > 10) throw bad;
            const u64 j = std::stoull(line.substr(0, gap));
            const string num = line.substr(gap + 1, line.find('/', gap) - gap - 1), den = line.find('/', gap) == string::npos ? "1" : line.substr(line.find('/', gap) + 1);
            if (j >= base.size() || !digits(den) || !digits(num[0] == '-' ? num.substr(1) : num)) throw bad;
            mpq_class q;
            q.get_num() = mpz_class(num, 10);
            q.get_den() = mpz_class(den, 10);
            if (q.get_den() == 0) throw bad;
            q.canonicalize();
            at.push_back(u32(j));
            exact.push_back(std::move(q));
        }
        if (std::is_sorted(at.begin(), at.end(), std::less_equal<u32>())) return;
        std::vector<u32> order(at.size()), index;
        for (u32 i = 0; i < order.size(); ++i) order[i] = i;
        std::sort(order.begin(), order.end(), [&](u32 x, u32 y) { return at[x] < at[y]; });
        std::vector<mpq_class> value;
        for (u32 i : order) {
            if (!index.empty() && index.back() == at[i]) throw Rejected{0, delta + ": index " + std::to_string(at[i]) + " occurs twice"};
            index.push_back(at[i]);
            value.push_back(std::move(exact[i]));
        }
        at.swap(index);
        exact.swap(value);
    }
    size_t cursor(size_t j) const { return size_t(std::lower_bound(at.begin(), at.end(), u32(j)) - at.begin()); }
    // Entry j. `c` comes from cursor() and moves forward with j. False when the entry is 0.
    bool get(size_t j, size_t& c, mpq_class& q) const {
        while (c < at.size() && at[c] < j) ++c;
        if (c < at.size() && at[c] == j) { q = exact[c]; return sgn(q) != 0; }
        const bool two = !tail.empty() && tail[j] << 1;
        if (!(base[j] << 1) && !two) return false;
        decode(base[j], q);
        if (two) { thread_local mpq_class r; decode(tail[j], r); q += r; }
        return sgn(q) != 0;
    }
};

// ---------------------------------------------------------------- sums

class TreeSum {                                     // partial sums of equal size, so long denominators meet late
    std::vector<mpq_class> level;
    u64 used = 0;

public:
    void add(mpq_class v) {
        size_t i = 0;
        for (; used >> i & 1; ++i) { v += level[i]; used ^= 1ull << i; }
        if (i >= level.size()) level.resize(i + 1);
        level[i] = std::move(v);
        used |= 1ull << i;
    }
    mpq_class total() const {
        mpq_class s;
        for (size_t i = 0; i < level.size(); ++i) if (used >> i & 1) s += level[i];
        return s;
    }
};

class Activity {                                    // A x, only for rows that a nonzero entry touches
    static constexpr u32 STRIPES = 4096;
    struct Stripe { std::mutex lock; std::deque<mpq_class> v; };
    std::vector<Stripe> stripe{STRIPES};
    std::vector<u32> slot;

public:
    explicit Activity(size_t m) : slot(m, NONE) {}
    void add(u32 i, const mpq_class& t) {
        Stripe& s = stripe[i % STRIPES];
        std::lock_guard<std::mutex> hold(s.lock);
        if (slot[i] == NONE) { slot[i] = u32(s.v.size()); s.v.push_back(t); }
        else s.v[slot[i]] += t;
    }
    const mpq_class* get(size_t i) const { return slot[i] == NONE ? nullptr : &stripe[i % STRIPES].v[slot[i]]; }
};

// ---------------------------------------------------------------- the check

constexpr u32 OBJ = UINT32_MAX - 1, DROP = UINT32_MAX - 2, MAX_COUNT = UINT32_MAX - 16;
struct Args {
    string model, plan, tail, delta, ray, ray_tail, ray_delta, dump, dump_rows;
    std::vector<string> expect;
    mpq_class eps = 0;
    bool ray_only = false, parse_only = false;
    unsigned threads = 8;
};

template <class F> void parallel(size_t n, unsigned threads, F f) {     // f(thread, begin, end) on consecutive ranges
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < threads; ++t)
        pool.emplace_back([&, t] { try { f(t, n * t / threads, n * (t + 1) / threads); } catch (const Rejected& r) { stop(r); } catch (const Bad& r) { stop({0, r.why}); } });
    for (auto& th : pool) th.join();
}

struct Worst { mpq_class d; u32 at = NONE; void see(const mpq_class& v, u32 i) { if (v > d || (at != NONE && v == d && i < at)) { d = v; at = i; } } };

struct Checker {
    Args a;
    Vector plan, ray;
    std::vector<const Vector*> vec;                 // the vectors in use: plan, ray
    std::vector<std::unique_ptr<Activity>> act;

    Names row_name, col_name;                       // row_name holds the N rows too
    std::vector<u32> row_code;                      // declared row -> constraint index, OBJ or DROP
    std::vector<u32> row_decl;                      // constraint index -> declared row
    std::vector<char> row_type;                     // by constraint index
    string objective, wanted_objective;
    bool maximise = false;

    std::vector<u32> rhs, range;                    // by constraint index: 0, or 1 + index into value_
    std::vector<u32> lo, hi;                        // by column: 0 no record, 1 infinite, else 2 + index into value_
    std::vector<Dec> value_;
    std::vector<bool> integer;
    std::vector<std::pair<u32, u32>> integer_range; // from markers
    mpq_class offset;
    bool have_offset = false;

    u64 records = 0, zeros = 0, dropped = 0, merged = 0, nnz = 0, cost_nnz = 0, rhs_records = 0, range_records = 0, bound_records = 0, dropped_rows = 0,
        skipped_sets = 0, infinite_text = 0, lines = 0;
    bool text_after = false;                        // text follows ENDATA. It has no meaning
    std::atomic<u64> print_sum{0};                  // fingerprint
    std::vector<TreeSum> cost_sum;                  // thread * vectors
    std::vector<bool> keep_row, keep_col;           // --dump-rows
    std::mutex keep_lock;
    FILE* dump = nullptr;

    void add_print(u64 v) { u64 old = print_sum; while (!print_sum.compare_exchange_weak(old, addmod(old, v))) {} }
    u32 store(const Dec& d) { value_.push_back(d); if (value_.size() > MAX_COUNT) throw Rejected{0, "too many numbers"}; return u32(value_.size()); }

    // ------------------------------------------------------------ COLUMNS, first step: text to numbers

    void parse(Block& b) const {
        b.entry.clear(); b.stop.clear(); b.cost.clear(); b.names.clear(); b.name_end.clear(); b.marks.clear(); b.mark_line.clear();
        b.records = b.zeros = b.dropped = b.merged = b.cost_records = 0;
        b.failed = false;
        const char *p = b.text.data(), *end = p + b.text.size();
        u64 line = b.line;
        string_view name;
        bool open = false, cost_seen = false;
        Dec cost;
        size_t first = 0;
        std::vector<Entry> tmp;
        auto close = [&] {                          // duplicates, zeros, order
            if (!open) return;
            bool sorted = true;
            for (size_t i = first + 1; i < b.entry.size() && sorted; ++i) sorted = b.entry[i - 1].row < b.entry[i].row;
            if (!sorted) {
                std::stable_sort(b.entry.begin() + long(first), b.entry.end(), [](const Entry& x, const Entry& y) { return x.row < y.row; });
                size_t w = first;
                for (size_t i = first; i < b.entry.size();) {
                    size_t j = i + 1;
                    while (j < b.entry.size() && b.entry[j].row == b.entry[i].row) ++j;
                    Entry e = b.entry[i];
                    if (j > i + 1) {
                        if (dup_reject) throw Bad{"column " + string(name) + " has two entries in row " + string(row_name[row_decl[e.row]]) + ". Choose --dialect dup=first or dup=sum"};
                        b.merged += j - i - 1;
                        if (!dup_first) {
                            mpq_class s = value(Dec{e.m, e.k});
                            for (size_t q = i + 1; q < j; ++q) s += value(Dec{b.entry[q].m, b.entry[q].k});
                            const Dec d = decimal(s);
                            e.m = d.m; e.k = d.k;
                        }
                    }
                    b.entry[w++] = e;
                    i = j;
                }
                b.entry.resize(w);
            }
            size_t w = first;
            for (size_t i = first; i < b.entry.size(); ++i) if (Dec{b.entry[i].m, b.entry[i].k}.sign()) b.entry[w++] = b.entry[i];
            b.zeros += b.entry.size() - w;
            b.entry.resize(w);
            first = w;
            b.stop.push_back(u32(w));
            b.cost.push_back(cost_seen ? cost : Dec{});
        };
        try {
            while (p < end) {
                const char* nl = static_cast<const char*>(memchr(p, '\n', size_t(end - p)));
                const char* next = nl ? nl + 1 : end;
                const char* e = nl ? nl : end;
                ++line;
                if (e > p && e[-1] == '\r') --e;
                const char* s = p;
                while (s < e && blank(*s)) ++s;
                if (*p == '*' || s == e) { p = next; continue; }
                const Fields f = fields(p, e, COLUMNS);
                p = next;
                if (f.marker) {
                    close();
                    open = false;
                    name = {};
                    if (f.f[4] != "'INTORG'" && f.f[4] != "'INTEND'") throw Bad{"marker " + string(f.f[4]) + " is not INTORG or INTEND, so the file is not an LP"};
                    b.marks.push_back({u32(b.stop.size()), f.f[4] == "'INTORG'"});
                    b.mark_line.push_back(line);
                    continue;
                }
                if (!f.comment.empty() && row_name.find(f.comment) != NONE) throw Bad{"'" + string(f.comment) + "' is a row name and also looks like an inline comment"};
                if (f.f[1].empty()) throw Bad{"no column name"};
                if (!open || f.f[1] != name) {
                    close();
                    open = true;
                    cost_seen = false;
                    name = f.f[1];
                    b.names.insert(b.names.end(), name.begin(), name.end());
                    b.name_end.push_back(u32(b.names.size()));
                }
                for (int h = 2; h < (f.two ? 6 : 4); h += 2) {
                    const u32 d = row_name.find(f.f[h]);
                    if (d == NONE) throw Bad{"row " + string(f.f[h]) + " is not declared"};
                    const Dec v = number(f.f[h + 1]);
                    const u32 code = row_code[d];
                    if (code == DROP) { ++b.dropped; continue; }
                    if (code == OBJ) {
                        ++b.cost_records;
                        if (cost_seen) {
                            if (dup_reject) throw Bad{"column " + string(name) + " has two entries in the objective. Choose --dialect dup=first or dup=sum"};
                            ++b.merged;
                            if (!dup_first) cost = decimal(value(cost) + value(v));
                        } else cost = v;
                        cost_seen = true;
                        continue;
                    }
                    ++b.records;
                    b.entry.push_back({v.m, v.k, code});
                }
            }
            close();
        } catch (const Bad& r) {
            b.failed = true;
            b.error = {line, r.why};
        }
    }
    static Dec decimal(const mpq_class& q) {        // a sum of decimals, as a decimal
        unsigned long two = mpz_scan1(q.get_den_mpz_t(), 0);
        mpz_class d = q.get_den() >> two;
        const unsigned long five = mpz_remove(d.get_mpz_t(), d.get_mpz_t(), mpz_class(5).get_mpz_t());
        const unsigned long k = std::max(two, five);
        const mpz_class m = q.get_num() * ten(unsigned(k)) / q.get_den();
        if (m.fits_slong_p() && abs(m) < 1000000000000000000l) return {m.get_si(), -int32_t(k)};
        return {reinterpret_cast<int64_t>(new Long{m, -int32_t(k)}), BIG};
    }

    // ------------------------------------------------------------ COLUMNS, second step: numbers to activities

    void apply(const Block& b, u32 first, unsigned thread, string& out) {
        u64 sum = 0;
        std::vector<size_t> cur;
        for (const Vector* v : vec) cur.push_back(v->cursor(first));
        std::vector<mpq_class> x(vec.size());
        mpq_class t;
        out.clear();
        size_t e = 0;
        for (size_t c = 0; c < b.stop.size(); ++c) {
            const u32 j = first + u32(c);
            Dec cost = b.cost[c];
            if (cost.sign()) {
                if (maximise) cost = negated(cost);
                sum = addmod(sum, record(2, 0, j, residue(cost)));
            }
            bool live[2] = {false, false};
            for (size_t v = 0; v < vec.size(); ++v) {
                live[v] = vec[v]->get(j, cur[v], x[v]);
                if (live[v] && cost.sign()) { value(cost, t); t *= x[v]; cost_sum[thread * 2 + v].add(t); }
            }
            const size_t begin = e;
            for (; e < b.stop[c]; ++e) {
                const Entry& q = b.entry[e];
                sum = addmod(sum, record(1, q.row, j, residue(Dec{q.m, q.k})));
                for (size_t v = 0; v < vec.size(); ++v)
                    if (live[v]) { value(Dec{q.m, q.k}, t); t *= x[v]; act[v]->add(q.row, t); }
            }
            if (!dump) continue;
            bool touched = keep_row.empty();
            for (size_t i = begin; i < e && !touched; ++i) touched = keep_row[b.entry[i].row];
            if (!touched) continue;
            if (!keep_row.empty()) { std::lock_guard<std::mutex> hold(keep_lock); keep_col[j] = true; }
            if (cost.sign()) { out += "c "; out += std::to_string(j); out += ' '; print(cost, out); out += '\n'; }
            for (size_t i = begin; i < e; ++i) {
                const Entry& q = b.entry[i];
                if (!keep_row.empty() && !keep_row[q.row]) continue;
                out += "a "; out += std::to_string(j); out += ' '; out += std::to_string(q.row); out += ' '; print(Dec{q.m, q.k}, out); out += '\n';
            }
        }
        add_print(sum);
    }

    void columns(Text& text) {
        std::mutex m;
        std::condition_variable todo, room, turn;
        std::deque<std::pair<u64, std::unique_ptr<Block>>> queue;
        std::vector<std::unique_ptr<Block>> idle;
        for (unsigned i = 0; i < a.threads + 2; ++i) idle.push_back(std::make_unique<Block>());
        bool done = false, in_integer = false;
        u64 commit = 0, written = 0;
        u32 integer_from = 0;
        std::vector<std::thread> pool;
        auto work = [&](unsigned id) {
            string out;
            for (;;) {
                std::unique_lock<std::mutex> hold(m);
                todo.wait(hold, [&] { return done || !queue.empty(); });
                if (queue.empty()) return;
                const u64 seq = queue.front().first;
                std::unique_ptr<Block> b = std::move(queue.front().second);
                queue.pop_front();
                hold.unlock();
                parse(*b);
                hold.lock();
                turn.wait(hold, [&] { return commit == seq; });
                if (b->failed) stop(b->error);
                const size_t base = col_name.size();
                if (base + b->stop.size() > MAX_COUNT) stop({b->line, "too many columns"});
                const u64 shift = col_name.text.size();
                col_name.text.insert(col_name.text.end(), b->names.begin(), b->names.end());
                for (u32 q : b->name_end) col_name.end.push_back(shift + q);
                for (size_t i = 0; i < b->marks.size(); ++i) {
                    const auto [c, on] = b->marks[i];
                    if (on == in_integer) stop({b->mark_line[i], on ? "INTORG inside INTORG" : "INTEND without INTORG"});
                    if (on) integer_from = u32(base) + c;
                    else integer_range.push_back({integer_from, u32(base) + c});
                    in_integer = on;
                }
                records += b->records; zeros += b->zeros; dropped += b->dropped; merged += b->merged; nnz += b->entry.size();
                for (const Dec& d : b->cost) cost_nnz += d.sign() != 0;
                if (!keep_row.empty()) { std::lock_guard<std::mutex> bits(keep_lock); keep_col.resize(col_name.size()); }
                for (const Vector* v : vec)
                    if (v->base.size() < col_name.size()) stop({0, v->files[0].first + ": " + std::to_string(v->base.size()) + " entries, and the model has more columns"});
                ++commit;
                hold.unlock();
                turn.notify_all();
                apply(*b, u32(base), id, out);
                hold.lock();
                if (dump) {
                    turn.wait(hold, [&] { return written == seq; });
                    if (fwrite(out.data(), 1, out.size(), dump) != out.size()) stop({0, "cannot write the dump"});
                    ++written;
                    turn.notify_all();
                }
                idle.push_back(std::move(b));
                hold.unlock();
                room.notify_one();
            }
        };
        for (unsigned t = 0; t < a.threads; ++t) pool.emplace_back([&, t] { try { work(t); } catch (const Rejected& r) { stop(r); } });
        for (u64 seq = 0, more = 1; more; ++seq) {
            std::unique_lock<std::mutex> hold(m);
            room.wait(hold, [&] { return !idle.empty(); });
            std::unique_ptr<Block> b = std::move(idle.back());
            idle.pop_back();
            hold.unlock();
            try { more = text.columns(*b); } catch (const Rejected& r) { stop(r); }      // the workers still wait
            hold.lock();
            queue.push_back({seq, std::move(b)});
            hold.unlock();
            todo.notify_one();
        }
        { std::lock_guard<std::mutex> hold(m); done = true; }
        todo.notify_all();
        for (auto& th : pool) th.join();
        if (in_integer) integer_range.push_back({integer_from, u32(col_name.size())});
        const u32 twice = col_name.index(a.threads);
        if (twice != NONE) throw Rejected{0, "column " + string(col_name[twice]) + " occurs in two separate places"};
        const size_t n = col_name.size();
        for (const Vector* v : vec)
            if (v->base.size() != n) throw Rejected{0, v->files[0].first + ": " + std::to_string(v->base.size()) + " entries, and the model has " + std::to_string(n) + " columns"};
        lo.assign(n, 0);
        hi.assign(n, 0);
        integer.assign(n, false);
        for (auto [x, y] : integer_range) for (u32 j = x; j < y; ++j) integer[j] = true;
    }

    // ------------------------------------------------------------ the other sections

    void row_line(const Fields& f) {
        const char type = f.f[0].size() == 1 ? char(f.f[0][0] & ~0x20) : '?';
        if (type != 'N' && type != 'L' && type != 'G' && type != 'E') throw Bad{"row type " + string(f.f[0]) + " is unknown"};
        if (f.f[1].empty()) throw Bad{"no row name"};
        if (row_name.size() > MAX_COUNT) throw Bad{"too many rows"};
        row_name.push(f.f[1]);
        if (type != 'N') { row_code.push_back(u32(row_type.size())); row_decl.push_back(u32(row_code.size() - 1)); row_type.push_back(type); return; }
        const bool chosen = wanted_objective.empty() ? objective.empty() : wanted_objective == f.f[1];
        if (chosen) objective = f.f[1];
        else { ++dropped_rows; if (dialect.is("nrows", "reject")) throw Bad{"a second N row, " + string(f.f[1])}; }
        row_code.push_back(chosen ? OBJ : DROP);
    }
    // False when the record belongs to a set that is not read.
    bool in_set(string_view set, bool& started, string& first) {
        if (!started) { started = true; first = set; return true; }
        if (set == first) return true;
        if (dialect.is("sets", "reject")) throw Bad{"a second set, '" + string(set) + "' after '" + first + "'. Choose --dialect sets=first"};
        ++skipped_sets;
        return false;
    }
    // Behind COLUMNS both name tables are complete. In COLUMNS only a row name can be meant, and parse() looks there.
    void refuse_declared(string_view note) const {
        if (note.empty()) return;
        for (const Names* t : {&row_name, &col_name}) if (t->find(note) != NONE) throw Bad{"'" + string(note) + "' is a declared name and also looks like an inline comment"};
    }
    void side_line(const Fields& f, bool is_rhs, bool take) {
        refuse_declared(f.comment);
        for (int h = 2; h < (f.two ? 6 : 4); h += 2) {
            const u32 d = row_name.find(f.f[h]);
            if (d == NONE) throw Bad{"row " + string(f.f[h]) + " is not declared"};
            Dec v;
            if (!parse_dec(f.f[h + 1], v)) number(f.f[h + 1]);
            const u32 code = row_code[d];
            if (code == OBJ || code == DROP) {
                if (v.k == TEXT_INF) throw Bad{"an infinite value on an N row"};
                if (!is_rhs && v.sign()) throw Bad{"RANGES on the N row " + string(f.f[h])};
                if (!is_rhs || code == DROP || !take) continue;
                if (have_offset) throw Bad{"a second RHS for the objective"};
                have_offset = true;
                offset = -value(v);
                if (maximise) offset = -offset;
                continue;
            }
            infinite_text += infinite(v) != 0;
            if (!take) continue;
            u32& at = is_rhs ? rhs[code] : range[code];
            if (at) throw Bad{string("a second ") + (is_rhs ? "RHS" : "RANGES") + " value for row " + string(f.f[h])};
            at = store(v);
            ++(is_rhs ? rhs_records : range_records);
        }
    }
    void bound_line(const Fields& f, bool take) {
        const string_view type = f.f[0];
        static const std::array<string_view, 9> known = {"LO", "UP", "FX", "FR", "MI", "PL", "BV", "LI", "UI"};
        if (std::find(known.begin(), known.end(), type) == known.end()) throw Bad{"bound type " + string(type) + " is not a bound of an LP"};
        refuse_declared(f.comment);
        const u32 j = col_name.find(f.f[2]);
        if (j == NONE) throw Bad{"column " + string(f.f[2]) + " is not declared"};
        Dec v;
        int inf = 0;
        if (no_value(type)) { if (!f.f[3].empty()) number(f.f[3]); }
        else {
            if (!parse_dec(f.f[3], v)) number(f.f[3]);
            inf = infinite(v);
            infinite_text += inf != 0;
        }
        const bool low = type == "LO" || type == "LI", up = type == "UP" || type == "UI";
        if ((low && inf > 0) || (up && inf < 0) || (type == "FX" && inf)) throw Bad{"this side of column " + string(f.f[2]) + " cannot be that infinity"};
        if (!take) return;
        ++bound_records;
        auto put = [&](std::vector<u32>& side, u32 id) {
            if (side[j]) throw Bad{"a second record sets the same side of column " + string(f.f[2])};
            side[j] = id;
        };
        if (type == "FR") { put(lo, 1); put(hi, 1); }
        else if (type == "MI") put(lo, 1);
        else if (type == "PL") put(hi, 1);
        else if (type == "BV") { put(lo, 1 + store(Dec{0, 0})); put(hi, 1 + store(Dec{1, 0})); integer[j] = true; }
        else {
            const u32 id = inf ? 1 : 1 + store(v);
            if (!up) put(lo, id);
            if (!low) put(hi, id);
            if (type[1] == 'I') integer[j] = true;
        }
    }

    string read() {                                 // returns the SHA-256 of the file
        Text text(a.model);
        Section sec = START;
        bool seen[END + 1] = {}, named = false, wait_sense = false, wait_name = false, started[3] = {}, sense_set = false;
        string first[3];
        string_view line;
        auto upper = [](string_view s) { string u(s); for (char& c : u) if (c >= 'a' && c <= 'z') c = char(c - 32); return u; };
        auto sense = [&](const string& w) {
            if (sense_set) throw Bad{"OBJSENSE is given twice"};
            if (w == "MAX" || w == "MAXIMIZE" || w == "MAXIMISE") maximise = true;
            else if (w != "MIN" && w != "MINIMIZE" && w != "MINIMISE") throw Bad{"OBJSENSE " + w + " is unknown"};
            sense_set = true;
            wait_sense = false;
        };
        auto once = [&](Section s, const char* name, bool order) {
            if (wait_sense) throw Bad{"OBJSENSE without a value"};
            if (wait_name) throw Bad{"OBJNAME without a value"};
            if (seen[s]) throw Bad{string("a second section ") + name};
            if (!order) throw Bad{string("section ") + name + " is out of order"};
            seen[s] = true;
            sec = s;
        };
        try {
            while (sec != END) {
                if (!text.next(line)) throw Bad{"the file ends before ENDATA"};
                const char *p = line.data(), *e = p + line.size();
                const char* s = p;
                while (s < e && blank(*s)) ++s;
                if (s == e || *p == '*') continue;
                if (s == p || wait_sense || wait_name) {            // a section line, or the value of OBJSENSE / OBJNAME in any column
                    string_view t[6], comment;
                    int n = 0;
                    if (line.substr(0, 4) == "NAME" && (line.size() == 4 || blank(line[4]))) { n = 1; t[0] = "NAME"; }
                    else n = words(p, e, ROWS, t, comment);
                    const string w = upper(t[0]);
                    if (wait_sense) { if (n != 1) throw Bad{"OBJSENSE takes one word"}; sense(w); continue; }
                    if (wait_name) { if (n != 1) throw Bad{"OBJNAME takes one name"}; wanted_objective = t[0]; wait_name = false; continue; }
                    static const std::array<string_view, 9> known = {"NAME", "OBJSENSE", "OBJNAME", "ROWS", "COLUMNS", "RHS", "RANGES", "BOUNDS", "ENDATA"};
                    if (std::find(known.begin(), known.end(), w) == known.end()) throw Bad{"section " + w + " is unknown or does not belong to an LP"};
                    if (n > (w == "OBJSENSE" || w == "OBJNAME" ? 2 : 1)) throw Bad{"section line with extra words, or a data line that starts in column 1"};
                    if (w == "NAME") { if (named || seen[ROWS]) throw Bad{"NAME is repeated or out of order"}; named = true; }
                    else if (w == "OBJSENSE") { once(SENSE, "OBJSENSE", !seen[COLUMNS]); wait_sense = true; if (n == 2) sense(upper(t[1])); }
                    else if (w == "OBJNAME") { once(OBJNAME, "OBJNAME", !seen[ROWS]); wait_name = n == 1; if (n == 2) wanted_objective = t[1]; }
                    else if (w == "ROWS") once(ROWS, "ROWS", true);
                    else if (w == "COLUMNS") {
                        once(COLUMNS, "COLUMNS", seen[ROWS]);
                        if (!wanted_objective.empty() && objective.empty()) throw Bad{"OBJNAME " + wanted_objective + " is not an N row"};
                        const u32 twice = row_name.index(a.threads);
                        if (twice != NONE) throw Bad{"row " + string(row_name[twice]) + " is declared twice"};
                        rhs.assign(row_type.size(), 0);
                        for (size_t v = 0; v < vec.size(); ++v) act.push_back(std::make_unique<Activity>(row_type.size()));
                        open_dump();
                        columns(text);
                    } else if (w == "RHS") once(RHS, "RHS", seen[COLUMNS]);
                    else if (w == "RANGES") { once(RANGES, "RANGES", seen[COLUMNS]); range.assign(row_type.size(), 0); }
                    else if (w == "BOUNDS") once(BOUNDS, "BOUNDS", seen[COLUMNS]);
                    else once(END, "ENDATA", seen[COLUMNS]);
                    continue;
                }
                if (sec != ROWS && sec != RHS && sec != RANGES && sec != BOUNDS) throw Bad{"data line outside a section that takes data"};
                const Fields f = fields(p, e, sec);
                if (sec == ROWS) row_line(f);
                else {
                    const int k = sec == RHS ? 0 : sec == RANGES ? 1 : 2;
                    const bool take = in_set(f.f[1], started[k], first[k]);
                    if (sec == BOUNDS) bound_line(f, take);
                    else side_line(f, sec == RHS, take);
                }
            }
            lines = text.line;
            while (text.next(line)) text_after = text_after || line.find_first_not_of(" \t") != string_view::npos;     // to the end, for the checksum
        } catch (const Bad& r) { throw Rejected{text.line, r.why}; }
        row_name.cell = {};
        col_name.cell = {};
        return text.digest();
    }
    void open_dump() {
        if (a.dump.empty()) return;
        dump = fopen(a.dump.c_str(), "wb");
        if (!dump) throw Rejected{0, "cannot write " + a.dump};
        fprintf(dump, "excert-model 1\n%s\n", dialect.line().c_str());
        if (a.dump_rows.empty()) return;
        keep_row.assign(row_type.size(), false);
        const string s = read_all(a.dump_rows);
        size_t kept = 0;
        for (size_t p = 0; p < s.size();) {
            const size_t q = std::min(s.find('\n', p), s.size());
            const string w = s.substr(p, q - p);
            p = q + 1;
            if (w.empty() || w.size() > 10 || w.find_first_not_of("0123456789") != string::npos || std::stoull(w) >= row_type.size() || keep_row[std::stoull(w)])
                throw Rejected{0, a.dump_rows + ": '" + w + "' is not a new row index"};
            keep_row[std::stoull(w)] = true;
            ++kept;
        }
        fprintf(dump, "subset %zu\n", kept);
    }

    // ------------------------------------------------------------ sides

    struct Box { bool has_lo, has_hi; mpq_class lo, hi; };
    void row_box(size_t i, Box& b) const {
        const char type = row_type[i];
        const Dec* v = rhs[i] ? &value_[rhs[i] - 1] : nullptr;
        const Dec* r = !range.empty() && range[i] ? &value_[range[i] - 1] : nullptr;
        const int inf = v ? infinite(*v) : 0;
        auto fail = [&](const char* why) { throw Rejected{0, "row " + string(row_name[row_decl[i]]) + ": " + why}; };
        b.has_lo = type != 'L';
        b.has_hi = type != 'G';
        if (inf) {
            if (r) fail("RANGES on an infinite RHS");
            if (type == 'E' || (type == 'L') != (inf > 0)) fail("the RHS is the wrong infinity");
            b.has_lo = b.has_hi = false;
            return;
        }
        if (v) value(*v, b.lo);
        else b.lo = 0;
        b.hi = b.lo;
        if (!r) return;
        const int far = infinite(*r);
        const bool down = type == 'L' || (type == 'E' && r->sign() < 0);     // the range opens below b
        if (far) { (down ? b.has_lo : b.has_hi) = false; return; }
        if (down) { b.has_lo = true; b.lo -= abs(value(*r)); }
        else { b.has_hi = true; b.hi += abs(value(*r)); }
    }
    void col_box(size_t j, Box& b) const {
        b.has_lo = lo[j] != 1;
        b.has_hi = hi[j] > 1;
        if (lo[j] > 1) value(value_[lo[j] - 2], b.lo);
        else b.lo = 0;
        if (b.has_hi) value(value_[hi[j] - 2], b.hi);
        if (!lo[j] && b.has_hi && sgn(b.hi) < 0) {
            if (dialect.is("negup", "reject")) throw Rejected{0, "column " + string(col_name[j]) + " has a negative upper bound and no lower bound record. Choose --dialect negup=zero or negup=minf"};
            if (dialect.is("negup", "minf")) b.has_lo = false;
        }
        if (!lo[j] && !hi[j] && integer[j]) {
            if (dialect.is("intdef", "reject")) throw Rejected{0, "integer column " + string(col_name[j]) + " has no bound record. Choose --dialect intdef=one or intdef=inf"};
            if (dialect.is("intdef", "one")) { b.has_hi = true; b.hi = 1; }
        }
    }

    // ------------------------------------------------------------ results

    struct Side {                                   // per thread
        u64 off = 0, over = 0, finite = 0, sum = 0;
        TreeSum total;
        Worst worst;
        string dump;
    };
    struct Result { u64 off = 0, over = 0, finite = 0; mpq_class total; Worst worst; };
    Result merge(std::vector<Side>& s) {
        Result r;
        TreeSum t;
        for (Side& p : s) {
            r.off += p.off; r.over += p.over; r.finite += p.finite;
            t.add(p.total.total());
            if (p.worst.at != NONE) r.worst.see(p.worst.d, p.worst.at);
            add_print(p.sum);
            if (dump && fwrite(p.dump.data(), 1, p.dump.size(), dump) != p.dump.size()) throw Rejected{0, "cannot write the dump"};
        }
        r.total = t.total();
        return r;
    }
    void sides_out(Side& s, char what, u64 tag, size_t i, const Box& b, bool show) {
        const u64 r = what == 'r' ? i : 0, c = what == 'r' ? 0 : i;
        s.sum = addmod(s.sum, b.has_lo ? (sgn(b.lo) ? record(tag, r, c, residue(b.lo)) : 0) : record(tag + 16, r, c, 1));
        s.sum = addmod(s.sum, b.has_hi ? (sgn(b.hi) ? record(tag + 1, r, c, residue(b.hi)) : 0) : record(tag + 17, r, c, 1));
        if (!dump || !show) return;
        s.dump += what; s.dump += ' '; s.dump += std::to_string(i); s.dump += ' ';
        s.dump += b.has_lo ? ::print(b.lo) : "-inf"; s.dump += ' ';
        s.dump += b.has_hi ? ::print(b.hi) : "inf"; s.dump += '\n';
    }
    // Distance of v from the box, for a plan, or from its recession cone, for a ray.
    static bool distance(const Box& b, const mpq_class& v, bool cone, mpq_class& d) {
        static const mpq_class zero;
        if (b.has_lo && v < (cone ? zero : b.lo)) { d = (cone ? zero : b.lo) - v; if (b.has_hi && !cone && v - b.hi > d) d = v - b.hi; return true; }
        if (b.has_hi && v > (cone ? zero : b.hi)) { d = v - (cone ? zero : b.hi); return true; }
        return false;
    }
    std::vector<Result> rows, cols;                 // by vector
    u64 integers = 0, free_cols = 0;

    void finish() {
        const size_t m = row_type.size(), n = col_name.size(), k = std::max<size_t>(vec.size(), 1);
        static const mpq_class zero;
        std::vector<std::vector<Side>> s(k);
        for (auto& v : s) v.resize(a.threads);
        parallel(m, a.threads, [&](unsigned t, size_t from, size_t to) {
            Box b;
            mpq_class d;
            for (size_t i = from; i < to; ++i) {
                row_box(i, b);
                sides_out(s[0][t], 'r', 3, i, b, keep_row.empty() || keep_row[i]);
                for (size_t v = 0; v < vec.size(); ++v) {
                    Side& o = s[v][t];
                    const mpq_class* x = act[v]->get(i);
                    o.finite += unsigned(b.has_lo) + unsigned(b.has_hi);
                    const bool cone = vec[v] == &ray;
                    if (!distance(b, x ? *x : zero, cone, d)) continue;
                    ++o.off;
                    o.over += cone || d > a.eps;
                    o.worst.see(d, u32(i));
                    o.total.add(d);
                }
            }
        });
        for (size_t v = 0; v < k; ++v) rows.push_back(merge(s[v]));
        for (auto& v : s) { v.clear(); v.resize(a.threads); }
        parallel(n, a.threads, [&](unsigned t, size_t from, size_t to) {
            Box b;
            mpq_class d;
            std::vector<mpq_class> x(vec.size());
            std::vector<size_t> cur;
            for (const Vector* v : vec) cur.push_back(v->cursor(from));
            for (size_t j = from; j < to; ++j) {
                col_box(j, b);
                sides_out(s[0][t], 'b', 5, j, b, keep_row.empty() || keep_col[j]);
                for (size_t v = 0; v < vec.size(); ++v) {
                    Side& o = s[v][t];
                    if (!vec[v]->get(j, cur[v], x[v])) x[v] = 0;
                    o.finite += unsigned(b.has_lo) + unsigned(b.has_hi);
                    if (!distance(b, x[v], vec[v] == &ray, d)) continue;
                    ++o.off;
                    ++o.over;
                    o.worst.see(d, u32(j));
                    o.total.add(d);
                }
            }
        });
        for (size_t v = 0; v < k; ++v) cols.push_back(merge(s[v]));
        for (size_t j = 0; j < n; ++j) { integers += integer[j]; free_cols += lo[j] == 1 && hi[j] < 2; }
        if (sgn(offset)) add_print(record(7, 0, 0, residue(offset)));
        if (dump) {
            fprintf(dump, "o %s\ns %s\ni %llu\nn %zu %zu %llu\nend\n", ::print(offset).c_str(), maximise ? "max" : "min", (unsigned long long)integers, m, n, (unsigned long long)nnz);
            if (fclose(dump)) throw Rejected{0, "cannot write the dump"};
        }
    }
};

// ---------------------------------------------------------------- report

string decimal18(const mpq_class& q, bool up) {
    mpz_class n = q.get_num() * ten(18), r;
    if (up) mpz_cdiv_q(r.get_mpz_t(), n.get_mpz_t(), q.get_den_mpz_t());
    else mpz_fdiv_q(r.get_mpz_t(), n.get_mpz_t(), q.get_den_mpz_t());
    string s = mpz_class(abs(r)).get_str();
    if (s.size() < 19) s.insert(0, 19 - s.size(), '0');
    s.insert(s.size() - 18, ".");
    return (sgn(r) < 0 ? "-" : "") + s;
}
string exact_json(const mpq_class& q) {
    return "{\"exact\": \"" + q.get_num().get_str() + "/" + q.get_den().get_str() + "\", \"down18\": \"" + decimal18(q, false) + "\", \"up18\": \"" + decimal18(q, true) + "\"}";
}
mpq_class rational(const string& s) {               // p/q, an integer, or a decimal
    const size_t bar = s.find('/');
    auto digits = [](const string& t) { return !t.empty() && t.find_first_not_of("0123456789") == string::npos; };
    if (bar != string::npos) {
        const string num = s.substr(0, bar), den = s.substr(bar + 1);
        if (!digits(num[0] == '-' ? num.substr(1) : num) || !digits(den) || mpz_class(den, 10) == 0) throw Rejected{0, "'" + s.substr(0, 80) + "' is not a rational number"};
        mpq_class q;
        q.get_num() = mpz_class(num, 10);
        q.get_den() = mpz_class(den, 10);
        q.canonicalize();
        return q;
    }
    return value(number(s));
}

int run(Args a) {
    const auto start = std::chrono::steady_clock::now();
    fixed_format = dialect.is("format", "fixed");
    dup_reject = dialect.is("dup", "reject");
    dup_first = dialect.is("dup", "first");
    inf_magnitude = dialect.is("inf", "1e20");
    Checker c;
    c.a = a;
    const bool with_plan = !a.plan.empty(), with_ray = !a.ray.empty();
    if (with_plan) { c.plan.label = "plan"; c.plan.load(a.plan, a.tail, a.delta); c.vec.push_back(&c.plan); }
    if (with_ray) { c.ray.label = "ray"; c.ray.load(a.ray, a.ray_tail, a.ray_delta); c.vec.push_back(&c.ray); }
    c.cost_sum.resize(a.threads * 2);
    const string model_sha = c.read();
    c.finish();

    const size_t m = c.row_type.size(), n = c.col_name.size();
    mpq_class cost[2];
    for (size_t v = 0; v < c.vec.size(); ++v) { TreeSum t; for (unsigned q = 0; q < a.threads; ++q) t.add(c.cost_sum[q * 2 + v].total()); cost[v] = t.total(); }
    char buf[64];
    std::map<string, string> found;                 // what --expect can name
    snprintf(buf, sizeof buf, "%016llx", (unsigned long long)c.print_sum.load());
    const string print = buf;
    found["fingerprint"] = print;
    found["sha256"] = model_sha;
    found["dims"] = std::to_string(m) + "," + std::to_string(n) + "," + std::to_string(c.nnz);
    std::map<string, mpq_class> number;

    string j = "{\n  \"program\": \"verify_primal_mps\",\n";
    string body;
    auto put = [&](const string& key, const string& v) { body += "  \"" + key + "\": " + v + ",\n"; };
    auto num = [](u64 v) { return std::to_string(v); };
    string dial;
    for (const auto& [k, v] : dialect.key) dial += (dial.empty() ? "" : ", ") + quoted(k) + ": " + quoted(v.first);
    put("model", "{\"file\": " + quoted(a.model) + ", \"sha256\": \"" + model_sha + "\", \"sense\": \"" + (c.maximise ? "max" : "min") + "\", \"rows\": " + num(m) + ", \"cols\": " + num(n) +
                     ", \"nnz\": " + num(c.nnz) + ", \"fingerprint\": \"" + print + "\",\n    \"objective\": " + quoted(c.objective) + ", \"cost_nnz\": " + num(c.cost_nnz) + ", \"offset\": " + exact_json(c.offset) +
                     ",\n    \"lines\": " + num(c.lines) + ", \"matrix_records\": " + num(c.records) + ", \"explicit_zeros\": " + num(c.zeros) + ", \"merged_duplicates\": " + num(c.merged) +
                     ", \"rhs_records\": " + num(c.rhs_records) + ", \"range_records\": " + num(c.range_records) + ", \"bound_records\": " + num(c.bound_records) +
                     ",\n    \"dropped_n_rows\": " + num(c.dropped_rows) + ", \"dropped_entries\": " + num(c.dropped) + ", \"skipped_set_records\": " + num(c.skipped_sets) + ", \"infinite_by_magnitude_or_text\": " + num(c.infinite_text) +
                     ", \"integer_columns\": " + num(c.integers) + ", \"free_columns\": " + num(c.free_cols) + ", \"relaxation\": " + (c.integers ? "true" : "false") + ", \"text_after_endata\": " + (c.text_after ? "true" : "false") + "}");
    put("dialect", "{" + dial + "}");
    bool good = true;
    string said;
    for (size_t v = 0; v < c.vec.size(); ++v) {
        const Vector& w = *c.vec[v];
        const bool cone = &w == &c.ray;
        const Checker::Result &r = c.rows[v], &b = c.cols[v];
        const mpq_class obj = cone ? cost[v] : cost[v] + c.offset;
        string f;
        for (const auto& [p, h] : w.files) found["files"] += (found["files"].empty() ? "" : ",") + h;
        for (const auto& [p, h] : w.files) f += (f.empty() ? "" : ", ") + ("{\"file\": " + quoted(p) + ", \"sha256\": \"" + h + "\"}");
        auto worst = [&](const Worst& x, const string& name) {
            return x.at == NONE ? string("null") : "{\"index\": " + num(x.at) + ", \"name\": " + quoted(name) + ", \"distance\": " + exact_json(x.d) + "}";
        };
        body += "  \"" + w.label + "\": {\"files\": [" + f + "], \"rational_overrides\": " + num(w.at.size()) + ", \"two_doubles\": " + (w.tail.empty() ? "false" : "true") +
                ",\n    \"" + (cone ? "slope" : "P") + "\": " + exact_json(obj) + (c.maximise ? string(",\n    \"value_in_file_sense\": ") + exact_json(-obj) : "") +
                ",\n    \"bound_violations\": " + num(b.over) + ", \"worst_bound\": " + worst(b.worst, b.worst.at == NONE ? "" : string(c.col_name[b.worst.at])) +
                ",\n    \"rows_off\": " + num(r.off) + ", \"rows_over_eps\": " + num(r.over) + ", \"worst_row\": " + worst(r.worst, r.worst.at == NONE ? "" : string(c.row_name[c.row_decl[r.worst.at]])) +
                ",\n    \"L1_row_distance\": " + exact_json(r.total) + ", \"finite_sides_compared\": " + num(r.finite + b.finite) + "},\n";
        good = good && !b.over && !r.over && (!cone || sgn(obj) < 0);
        const string p = cone ? "ray_" : "";
        number[cone ? "slope" : "P"] = obj;
        number[p + "L1"] = r.total;
        number[p + "worst"] = r.worst.d;
        printf("%-5s %s 18 dp      : %s / %s\n", w.label.c_str(), cone ? "c'd" : " P ", decimal18(obj, false).c_str(), decimal18(obj, true).c_str());
        printf("%-5s bound violations : %llu\n", w.label.c_str(), (unsigned long long)b.over);
        printf("%-5s rows off / over  : %llu / %llu   worst %s  L1 %s\n", w.label.c_str(), (unsigned long long)r.off, (unsigned long long)r.over, r.worst.at == NONE ? "0" : decimal18(r.worst.d, true).c_str(), decimal18(r.total, true).c_str());
    }
    put("eps", exact_json(a.eps));
    string missed;
    for (const string& e : a.expect) {
        const size_t eq = e.find('=');
        const string key = e.substr(0, eq);
        string want = eq == string::npos ? "" : e.substr(eq + 1);
        if (!want.empty() && want[0] == '@') { want = read_all(want.substr(1)); while (!want.empty() && want.back() <= ' ') want.pop_back(); }
        bool same;
        if (found.count(key)) same = found[key] == want;
        else if (number.count(key)) same = number[key] == rational(want);
        else throw Rejected{0, "--expect " + key + " does not name a value of this run"};
        if (!same) missed += (missed.empty() ? "" : ", ") + quoted(key);
    }
    const bool claims = missed.empty();
    put("claims_checked", num(a.expect.size()));
    put("claims_missed", "[" + missed + "]");
    const string status = a.parse_only ? "PARSED" : with_ray ? (with_plan ? "UNBOUNDED" : "DUAL_INFEASIBLE") : "PRIMAL_FEASIBLE";
    const bool valid = good && claims;
    if (a.parse_only) said = "the file is an LP under this dialect";
    else if (with_ray && with_plan) said = "F(eps) is not empty and the cost has no lower bound on it";
    else if (with_ray) said = "the recession cone holds a direction of negative cost, so no dual solution exists";
    else said = "the plan is in F(eps), so OPT(eps) <= P";
    long peak = 0;
    const string proc = [] { FILE* f = fopen("/proc/self/status", "r"); string t(4096, '\0'); t.resize(f ? fread(&t[0], 1, t.size(), f) : 0); if (f) fclose(f); return t; }();
    if (const size_t at = proc.find("VmHWM:"); at != string::npos) peak = std::atol(proc.c_str() + at + 6) / 1024;
    const double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    snprintf(buf, sizeof buf, "%.3f, \"peak_rss_mib\": %ld, \"threads\": %u", sec, peak, a.threads);
    j += "  \"status\": \"" + string(valid ? status : "FAILED") + "\",\n  \"valid\": " + (valid ? "true" : "false") + ",\n  \"claim\": " + quoted(valid ? said : "none") + ",\n" + body + "  \"seconds\": " + buf + "\n}\n";
    if (!json_path.empty()) write_text(json_path, j);
    printf("model rows cols nnz    : %zu %zu %llu   fingerprint %s\n", m, n, (unsigned long long)c.nnz, print.c_str());
    if (!claims) printf("claims missed          : %s\n", missed.c_str());
    printf("seconds / peak RSS     : %.1f / %ld MiB\n", sec, peak);
    printf("VERDICT                : %s\n", valid ? (status + ": " + said).c_str() : "FAILED");
    return valid ? 0 : 1;
}

int main(int argc, char** argv) {
    signal(SIGPIPE, SIG_IGN);                       // a decompressor that stops shows in its exit code
    try {
        Args a;
        std::vector<string> pos;
        for (int i = 1; i < argc; ++i) if (string(argv[i]) == "--json" && i + 1 < argc) json_path = argv[i + 1];
        for (int i = 1; i < argc; ++i) {
            const string o = argv[i];
            auto next = [&]() -> string { if (i + 1 >= argc) throw Rejected{0, o + " needs a value"}; return argv[++i]; };
            if (o == "--tail") a.tail = next();
            else if (o == "--delta") a.delta = next();
            else if (o == "--unbounded") a.ray = next();
            else if (o == "--ray-only") { a.ray = next(); a.ray_only = true; }
            else if (o == "--ray-tail") a.ray_tail = next();
            else if (o == "--ray-delta") a.ray_delta = next();
            else if (o == "--eps") { a.eps = rational(next()); if (sgn(a.eps) < 0) throw Rejected{0, "--eps is negative"}; }
            else if (o == "--dialect") dialect.set(next());
            else if (o == "--expect") a.expect.push_back(next());
            else if (o == "--json") json_path = next();
            else if (o == "--dump") a.dump = next();
            else if (o == "--dump-rows") a.dump_rows = next();
            else if (o == "--parse-only") a.parse_only = true;
            else if (o == "--threads") { const string t = next(); if (t.empty() || t.size() > 3 || t.find_first_not_of("0123456789") != string::npos || t == "0") throw Rejected{0, "--threads needs a positive count"}; a.threads = unsigned(std::stoul(t)); }
            else if (o.size() > 1 && o[0] == '-') throw Rejected{0, "unknown option " + o};
            else pos.push_back(o);
        }
        const size_t want = a.parse_only || a.ray_only ? 1 : 2;
        if (pos.size() != want || (a.parse_only && !a.ray.empty())) throw Rejected{0, "usage: verify_primal_mps MODEL PLAN.f64 [--unbounded RAY.f64] | MODEL --ray-only RAY.f64 | MODEL --parse-only   (options: see the source header)"};
        a.model = pos[0];
        if (want == 2) a.plan = pos[1];
        if (a.dump.empty() && !a.dump_rows.empty()) throw Rejected{0, "--dump-rows needs --dump"};
        return run(a);
    } catch (const Rejected& r) { stop(r); }
    catch (const Bad& r) { stop({0, r.why}); }
    catch (const std::exception& e) { stop({0, string("internal error: ") + e.what()}); }
}
