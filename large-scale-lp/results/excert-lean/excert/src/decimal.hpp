// Exact numbers: decimal literals -> rationals, literal pool, binary64 rounding, unevaluated sums of two doubles,
// exact accumulators, residues modulo the Mersenne prime 2^61 - 1.
#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <deque>
#include <limits>
#include <mutex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

namespace excert {
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using i128 = __int128;
using u128 = unsigned __int128;
using sv = std::string_view;
using Id = u32;  // index into the literal pool; NOID = infinite or absent
constexpr Id NOID = UINT32_MAX;
constexpr double DINF = std::numeric_limits<double>::infinity();

struct Rejected : std::runtime_error {
    using std::runtime_error::runtime_error;
};

struct CoreLimit : std::runtime_error {  // an exact computation is given up; the attempt fails, the program goes on
    using std::runtime_error::runtime_error;
};

// ---- arithmetic modulo p = 2^61 - 1
constexpr u64 P61 = (u64(1) << 61) - 1;
inline u64 red61(u128 x) {
    x = (x & P61) + (x >> 61);  // below 2^68
    u64 r = u64(x & P61) + u64(x >> 61);
    return r >= P61 ? r - P61 : r;
}
inline u64 mul61(u64 a, u64 b) {  // a, b < p
    u128 x = u128(a) * b;
    u64 r = u64(x & P61) + u64(x >> 61);
    return r >= P61 ? r - P61 : r;
}
inline u64 add61(u64 a, u64 b) { u64 r = a + b; return r >= P61 ? r - P61 : r; }
inline u64 sub61(u64 a, u64 b) { return a >= b ? a - b : a + P61 - b; }
inline u64 neg61(u64 a) { return a ? P61 - a : 0; }
inline u64 pow61(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = mul61(a, a)) if (e & 1) r = mul61(r, a);
    return r;
}
inline u64 inv61(u64 a) { return pow61(a, P61 - 2); }
inline u64 res61(const mpz_class& z) { return mpz_fdiv_ui(z.get_mpz_t(), P61); }
inline u64 res61(const mpq_class& q) {
    u64 n = res61(q.get_num());
    return q.get_den() == 1 ? n : mul61(n, inv61(res61(q.get_den())));
}
inline u64 splitmix(u64 z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

inline const mpz_class& pow5(unsigned k) {
    static std::deque<mpz_class> t{mpz_class(1)};
    static std::mutex mu;
    static std::atomic<size_t> ready{1};
    static std::array<const mpz_class*, 4096> fast{&t[0]};
    if (k < fast.size() && k < ready.load(std::memory_order_acquire)) return *fast[k];
    std::lock_guard<std::mutex> g(mu);
    while (t.size() <= k) {
        t.push_back(t.back() * 5);
        if (t.size() <= fast.size()) fast[t.size() - 1] = &t.back(), ready.store(t.size(), std::memory_order_release);
    }
    return t[k];
}

// ---- rational -> binary64, correctly rounded (nearest, ties to even)
inline double nearest(const mpq_class& q) {
    int s = sgn(q);
    if (!s) return 0.0;
    double d = std::fabs(mpq_get_d(q.get_mpq_t()));  // GMP truncates toward zero
    if (std::isinf(d)) return s * d;
    double up = std::nextafter(d, DINF);
    if (std::isinf(up)) {  // above the largest finite value: 2^1024 - 2^970 is the rounding boundary
        mpz_class lim = (mpz_class(1) << 1024) - (mpz_class(1) << 970);
        return abs(q) >= lim ? s * DINF : s * d;
    }
    mpq_class mid = mpq_class(d) + mpq_class(up);
    mid /= 2;
    int c = cmp(abs(q), mid);
    if (c > 0) return s * up;
    if (c < 0) return s * d;
    int e;
    return i64(std::ldexp(std::frexp(d, &e), 53)) & 1 ? s * up : s * d;
}
struct DD {
    double a = 0, b = 0;
};
/// closest unevaluated sum of two doubles. exact is set if nothing is lost.
inline DD to_dd(const mpq_class& q, bool* exact = nullptr) {
    DD r;
    r.a = nearest(q);
    if (std::isinf(r.a)) throw CoreLimit("a value is beyond the range of binary64");  // GMP aborts on infinite doubles
    mpq_class rest = q - mpq_class(r.a);
    r.b = nearest(rest);
    if (exact) *exact = rest == mpq_class(r.b);
    return r;
}
inline mpq_class from_dd(double a, double b) {
    mpq_class q(a);
    if (b != 0) q += mpq_class(b);
    return q;
}

// ---- text -> rational. [+-] digits [. digits] [(e|E|d|D) [+-] digits]. At most 9 digits of the exponent count after its leading zeros
inline bool parse_decimal(sv s, mpq_class& out) {
    size_t i = 0;
    bool neg = false;
    if (i < s.size() && (s[i] == '+' || s[i] == '-')) neg = s[i++] == '-';
    std::string dig;
    long k = 0;
    bool any = false, dot = false;
    for (; i < s.size(); i++) {
        char ch = s[i];
        if (ch >= '0' && ch <= '9') {
            any = true;
            if (!dig.empty() || ch != '0') dig.push_back(ch);
            if (dot) k--;
        } else if (ch == '.' && !dot) dot = true;
        else break;
    }
    if (!any) return false;
    if (i < s.size()) {
        char ch = s[i];
        if (ch != 'e' && ch != 'E' && ch != 'd' && ch != 'D') return false;
        i++;
        bool en = false;
        if (i < s.size() && (s[i] == '+' || s[i] == '-')) en = s[i++] == '-';
        if (i == s.size()) return false;
        while (i + 1 < s.size() && s[i] == '0') i++;
        const size_t from = i;
        long e = 0;
        for (; i < s.size(); i++) {
            if (s[i] < '0' || s[i] > '9' || i - from == 9) return false;
            e = e * 10 + (s[i] - '0');
        }
        k += en ? -e : e;
    }
    if (k > 100000 || k < -100000) return false;
    if (dig.empty()) { out = 0; return true; }
    while (dig.size() > 1 && dig.back() == '0') dig.pop_back(), k++;
    mpz_class n;
    n.set_str(dig, 10);
    if (neg) n = -n;
    mpz_class p;
    mpz_ui_pow_ui(p.get_mpz_t(), 10, k < 0 ? -k : k);
    if (k >= 0) out = mpq_class(n * p);
    else { out.get_num() = n; out.get_den() = p; out.canonicalize(); }
    return true;
}
/// "p/q", integer or decimal
inline bool parse_rational(sv s, mpq_class& out) {
    size_t c = s.find('/');
    if (c == sv::npos) return parse_decimal(s, out);
    mpq_class a, b;
    if (!parse_decimal(s.substr(0, c), a) || !parse_decimal(s.substr(c + 1), b) || b == 0) return false;
    out = a / b;
    return true;
}
/// decimal with `dp` digits, rounded toward -inf (dir < 0) or +inf (dir > 0)
inline std::string decimal_out(const mpq_class& q, int dp, int dir) {
    mpz_class p, n, d;
    mpz_ui_pow_ui(p.get_mpz_t(), 10, dp);
    n = q.get_num() * p;
    if (dir < 0) mpz_fdiv_q(d.get_mpz_t(), n.get_mpz_t(), q.get_den().get_mpz_t());
    else mpz_cdiv_q(d.get_mpz_t(), n.get_mpz_t(), q.get_den().get_mpz_t());
    std::string s = mpz_class(abs(d)).get_str();
    if ((int)s.size() <= dp) s.insert(0, dp + 1 - s.size(), '0');
    s.insert(s.size() - dp, ".");
    return (sgn(d) < 0 ? "-" : "") + s;
}

inline u64 hash_bytes(const char* p, size_t n) {
    u64 h = 0x9e3779b97f4a7c15ull ^ (n * 0xff51afd7ed558ccdull);
    while (n >= 8) {
        u64 w;
        memcpy(&w, p, 8);
        h = (h ^ w) * 0xbf58476d1ce4e5b9ull;
        h ^= h >> 32;
        p += 8, n -= 8;
    }
    if (n) {
        u64 w = 0;
        memcpy(&w, p, n);
        h = (h ^ w) * 0x94d049bb133111ebull;
        h ^= h >> 29;
    }
    h *= 0xbf58476d1ce4e5b9ull;
    return h ^ (h >> 32);
}

/// append-only set of byte strings, numbered in order of insertion
class Names {
    std::vector<char> arena_;
    std::vector<u64> off_{0};
    std::vector<u64> slot_ = std::vector<u64>(1 << 12, 0);  // high half: hash tag, low half: index + 1
    size_t probe(sv s, u64 h) const {
        size_t mask = slot_.size() - 1, i = h & mask;
        while (slot_[i] && ((slot_[i] >> 32) != (h >> 32) || at(u32(slot_[i]) - 1) != s)) i = (i + 1) & mask;
        return i;
    }
public:
    size_t size() const { return off_.size() - 1; }
    sv at(size_t i) const { return {arena_.data() + off_[i], size_t(off_[i + 1] - off_[i])}; }
    u32 find(sv s) const { return u32(slot_[probe(s, hash_bytes(s.data(), s.size()))]) - 1; }  // NOID if absent
    u32 add(sv s, bool& fresh) {
        if (size() * 2 >= slot_.size()) {
            slot_.assign(slot_.size() * 4, 0);
            for (size_t i = 0; i < size(); i++) {
                u64 h = hash_bytes(at(i).data(), at(i).size());
                slot_[probe(at(i), h)] = (h >> 32 << 32) | (i + 1);
            }
        }
        u64 h = hash_bytes(s.data(), s.size());
        size_t i = probe(s, h);
        fresh = !slot_[i];
        if (!fresh) return u32(slot_[i]) - 1;
        if (size() >= NOID - 2) throw Rejected("too many names");
        arena_.insert(arena_.end(), s.begin(), s.end());
        off_.push_back(arena_.size());
        slot_[i] = (h >> 32 << 32) | size();
        return u32(size() - 1);
    }
    void drop_index() { std::vector<u64>().swap(slot_); }
    std::vector<char>& arena() { return arena_; }
    std::vector<u64>& offsets() { return off_; }
};

/// value = num * 2^e2 / 5^e5 (every decimal has this form). e5 == BAD5 for a general rational.
struct Parts {
    mpz_class num;
    i64 small = 0;  // num if it fits, else 0
    int e2 = 0;
    unsigned e5 = 0;
};
constexpr unsigned BAD5 = UINT32_MAX;
inline Parts split(const mpq_class& q) {
    Parts r;
    r.num = q.get_num();
    if (r.num == 0) return r;
    mpz_class d = q.get_den();
    long a = mpz_scan1(d.get_mpz_t(), 0);
    d >>= a;
    r.e2 = -a;
    while (d != 1) {
        if (!mpz_divisible_ui_p(d.get_mpz_t(), 5)) { r.e5 = BAD5; return r; }
        mpz_divexact_ui(d.get_mpz_t(), d.get_mpz_t(), 5);
        r.e5++;
    }
    long z = mpz_scan1(r.num.get_mpz_t(), 0);
    r.num >>= z;
    r.e2 += z;
    if (r.num.fits_slong_p() && abs(r.num) < (mpz_class(1) << 62)) r.small = r.num.get_si();
    return r;
}

/// pool of distinct values. Equal ids <=> equal values.
class Literals {
    Names text_;
    std::vector<Id> text_id_;
    std::vector<u32> slot_ = std::vector<u32>(1 << 12, 0);  // by residue; index + 1
public:
    std::deque<mpq_class> value;
    std::deque<Parts> parts;
    std::vector<double> near;
    std::vector<u64> res;
    Literals() { intern(mpq_class(0)), intern(mpq_class(1)); }  // ids 0 and 1
    size_t size() const { return value.size(); }
    Id intern(const mpq_class& q) {
        if (value.size() * 2 >= slot_.size()) {
            slot_.assign(slot_.size() * 4, 0);
            for (size_t i = 0; i < value.size(); i++) {
                size_t h = splitmix(res[i]) & (slot_.size() - 1);
                while (slot_[h]) h = (h + 1) & (slot_.size() - 1);
                slot_[h] = u32(i) + 1;
            }
        }
        u64 r = res61(q);
        size_t h = splitmix(r) & (slot_.size() - 1);
        for (; slot_[h]; h = (h + 1) & (slot_.size() - 1))
            if (res[slot_[h] - 1] == r && value[slot_[h] - 1] == q) return slot_[h] - 1;
        if (value.size() >= (1u << 31) - 2) throw Rejected("too many distinct numbers");
        value.push_back(q);
        parts.push_back(split(q));
        near.push_back(nearest(q));
        res.push_back(r);
        slot_[h] = u32(value.size());
        return slot_[h] - 1;
    }
    /// NOID if the text is not a number
    Id id(sv s) {
        u32 t = text_.find(s);
        if (t != NOID) return text_id_[t];
        mpq_class q;
        if (!parse_decimal(s, q)) return NOID;
        bool fresh;
        text_.add(s, fresh);
        text_id_.push_back(intern(q));
        return text_id_.back();
    }
    size_t texts() const { return text_.size(); }
    void drop_text() { text_ = Names(); std::vector<Id>().swap(text_id_); }
};

/// exact sum of products. Decimal times dyadic terms share one integer, so no gcd is needed; other terms go to a rational sum.
class Acc {
    mpz_class s_, t_;
    long e2_ = 0;
    unsigned e5_ = 0;
    std::vector<mpq_class> q_;  // carry-chain of partial sums (balanced tree)
    std::vector<unsigned> lev_;
    size_t nq_ = 0;
    mpq_class tq_;
    void merge(long e2, unsigned e5) {  // s += t * 2^e2 / 5^e5
        if (e5 > e5_) { s_ *= pow5(e5 - e5_); e5_ = e5; }
        else if (e5 < e5_) t_ *= pow5(e5_ - e5);
        if (e2 > e2_) t_ <<= (e2 - e2_);
        else if (e2 < e2_) { s_ <<= (e2_ - e2); e2_ = e2; }
        s_ += t_;
    }
    void push() {  // adds tq_
        unsigned l = 0;
        while (nq_ && lev_[nq_ - 1] == l) { tq_ += q_[nq_ - 1]; nq_--; l++; }
        if (nq_ == q_.size()) q_.emplace_back(), lev_.push_back(0);
        swap(q_[nq_], tq_);
        lev_[nq_++] = l;
    }
public:
    void clear() { s_ = 0; e2_ = 0; e5_ = 0; nq_ = 0; }
    void add(const Parts& a, double x) {
        if (x == 0 || a.num == 0) return;
        int e;
        i64 m = i64(std::ldexp(std::frexp(x, &e), 53));
        int z = __builtin_ctzll(u64(m));
        m >>= z;
        e += z - 53;
        mpz_mul_si(t_.get_mpz_t(), a.num.get_mpz_t(), m);
        merge(long(a.e2) + e, a.e5);
    }
    void add(const Parts& a, const Parts& b) {
        if (a.num == 0 || b.num == 0) return;
        mpz_mul(t_.get_mpz_t(), a.num.get_mpz_t(), b.num.get_mpz_t());
        merge(long(a.e2) + b.e2, a.e5 + b.e5);
    }
    /// a * num / 2^e
    void add(const Parts& a, const mpz_class& num, unsigned long e) {
        if (a.num == 0) return;
        mpz_mul(t_.get_mpz_t(), a.num.get_mpz_t(), num.get_mpz_t());
        merge(long(a.e2) - long(e), a.e5);
    }
    void add(const mpq_class& a, const mpq_class& b) {
        if (sgn(a) == 0 || sgn(b) == 0) return;
        tq_ = a * b;
        push();
    }
    void add(const mpq_class& a) {
        if (sgn(a) == 0) return;
        tq_ = a;
        push();
    }
    void sub(const Parts& a) {
        if (a.num == 0) return;
        mpz_neg(t_.get_mpz_t(), a.num.get_mpz_t());
        merge(a.e2, a.e5);
    }
    void get(mpq_class& out) {
        if (s_ == 0) out = 0;
        else {
            unsigned long z = mpz_scan1(s_.get_mpz_t(), 0);
            long e = e2_;
            if (e < 0) { unsigned long k = std::min<unsigned long>(z, -e); s_ >>= k; e += k; e2_ = e; }
            out.get_num() = s_;
            out.get_den() = pow5(e5_);
            if (e > 0) out.get_num() <<= e;
            if (e < 0) out.get_den() <<= -e;
            if (e5_) out.canonicalize();
        }
        for (size_t i = nq_; i-- > 0;) out += q_[i];
    }
};

/// calls f(lo, hi, thread) on blocks of [0, n)
template <class F>
void parallel_for(size_t n, int threads, size_t block, F f) {
    if (threads <= 1 || n <= block) { if (n) f(size_t(0), n, 0); return; }
    std::atomic<size_t> next{0};
    std::vector<std::thread> t;
    std::exception_ptr err;
    std::mutex mu;
    for (int k = 0; k < threads; k++)
        t.emplace_back([&, k] {
            try {
                for (size_t a; (a = next.fetch_add(block)) < n;) f(a, std::min(n, a + block), k);
            } catch (...) {
                std::lock_guard<std::mutex> g(mu);
                err = std::current_exception();
                next = n;
            }
        });
    for (auto& q : t) q.join();
    if (err) std::rethrow_exception(err);
}
}  // namespace excert
