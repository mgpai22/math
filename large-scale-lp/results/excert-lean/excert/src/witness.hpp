// Points with exact entries, exact values of a plan and of a price vector, witness files.
#pragma once
#include "mps_reader.hpp"

namespace excert {
/// a point. An entry is a sum of two doubles, a literal of the pool, or a rational.
class Point {
    static constexpr u32 RAT = 1u << 31;
    std::vector<double> a_, b_;
    std::vector<u32> ref_;
    std::deque<mpq_class> pool_;
    const Literals* L_ = nullptr;
public:
    Point() = default;
    Point(const Literals& l, size_t n) : a_(n, 0), b_(n, 0), ref_(n, NOID), L_(&l) {}
    size_t size() const { return a_.size(); }
    void set(size_t k, double v, double tail = 0) { a_[k] = v, b_[k] = tail, ref_[k] = NOID; }
    void set_lit(size_t k, Id id) { a_[k] = L_->near[id], b_[k] = 0, ref_[k] = id; }
    void set(size_t k, const mpq_class& q) {
        bool ex;
        DD d = to_dd(q, &ex);
        a_[k] = d.a, b_[k] = d.b;
        if (ex) ref_[k] = NOID;
        else if (ref_[k] != NOID && (ref_[k] & RAT)) pool_[ref_[k] ^ RAT] = q;
        else ref_[k] = RAT | u32(pool_.size()), pool_.push_back(q);
    }
    void assign(size_t k, const Point& o) {
        if (o.is_rational(k)) { set(k, o.pool_[o.ref_[k] ^ RAT]); return; }
        a_[k] = o.a_[k], b_[k] = o.b_[k], ref_[k] = o.ref_[k];
    }
    double near(size_t k) const { return a_[k]; }
    double tail(size_t k) const { return b_[k]; }
    bool is_rational(size_t k) const { return ref_[k] != NOID && (ref_[k] & RAT); }
    bool is_lit(size_t k, Id id) const { return ref_[k] == id; }
    bool same(size_t k, const Point& o) const {
        return ref_[k] == o.ref_[k] && a_[k] == o.a_[k] && b_[k] == o.b_[k] && (!is_rational(k) || pool_[ref_[k] ^ RAT] == o.pool_[o.ref_[k] ^ RAT]);
    }
    bool zero(size_t k) const { return a_[k] == 0 && (ref_[k] == NOID || ref_[k] == 0); }
    mpq_class get(size_t k) const {
        if (ref_[k] == NOID) return from_dd(a_[k], b_[k]);
        return ref_[k] & RAT ? pool_[ref_[k] ^ RAT] : L_->value[ref_[k]];
    }
    /// acc += coefficient * entry
    void mul_into(Acc& acc, Id coef, size_t k) const {
        const Parts& p = L_->parts[coef];
        u32 r = ref_[k];
        if (p.e5 == BAD5) { acc.add(L_->value[coef], get(k)); return; }
        if (r == NOID) { acc.add(p, a_[k]); if (b_[k] != 0) acc.add(p, b_[k]); }
        else if (r & RAT) {
            const mpq_class& q = pool_[r ^ RAT];
            unsigned long e = mpz_scan1(q.get_den_mpz_t(), 0);
            if (mpz_sizeinbase(q.get_den_mpz_t(), 2) == e + 1) acc.add(p, q.get_num(), e);  // a dyadic number needs no gcd
            else acc.add(L_->value[coef], q);
        }
        else if (L_->parts[r].e5 != BAD5) acc.add(p, L_->parts[r]);
        else acc.add(L_->value[coef], L_->value[r]);
    }
    int sign(size_t k) const {
        if (a_[k] != 0) return a_[k] > 0 ? 1 : -1;
        return ref_[k] == NOID ? 0 : is_rational(k) ? sgn(pool_[ref_[k] ^ RAT]) : sgn(L_->value[ref_[k]]);
    }
    /// entry compared with a literal, exactly
    int cmp_lit(size_t k, Id id) const {
        if (ref_[k] == id) return 0;
        double d = L_->near[id];
        if (a_[k] < d) return -1;  // both are correctly rounded, so rounding keeps the order
        if (a_[k] > d) return 1;
        return cmp(get(k), L_->value[id]);
    }
    size_t rationals() const { size_t c = 0; for (u32 r : ref_) c += r != NOID && (r & RAT); return c; }
    size_t max_bits() const {
        size_t b = 0;
        for (size_t k = 0; k < size(); k++) if (is_rational(k)) b = std::max(b, mpz_sizeinbase(pool_[ref_[k] ^ RAT].get_den_mpz_t(), 2));
        return b;
    }
    void write(const std::string& stem) const {
        auto raw = [&](const std::string& p, const std::vector<double>& v) {
            FILE* f = fopen(p.c_str(), "wb");
            if (!f || (v.size() && fwrite(v.data(), 8, v.size(), f) != v.size()) || fclose(f)) throw std::runtime_error("cannot write " + p);
        };
        raw(stem + ".f64", a_);
        bool tail = false;
        for (double v : b_) tail |= v != 0;
        if (tail) raw(stem + ".tail.f64", b_);
        else ::unlink((stem + ".tail.f64").c_str());
        FILE* f = nullptr;
        std::map<Id, bool> plain;  // literals that two doubles represent
        for (size_t k = 0; k < size(); k++) {
            if (ref_[k] == NOID) continue;
            if (!is_rational(k)) {
                auto [it, fresh] = plain.emplace(ref_[k], false);
                if (fresh) it->second = mpq_class(L_->near[ref_[k]]) == L_->value[ref_[k]];
                if (it->second) continue;
            }
            if (!f && !(f = fopen((stem + ".delta").c_str(), "w"))) throw std::runtime_error("cannot write " + stem + ".delta");
            mpq_class q = get(k);
            fprintf(f, "%zu ", k);
            mpz_out_str(f, 10, q.get_num_mpz_t());
            fputc('/', f);
            mpz_out_str(f, 10, q.get_den_mpz_t());
            fputc('\n', f);
        }
        if (f && fclose(f)) throw std::runtime_error("write error on " + stem + ".delta");
        if (!f) ::unlink((stem + ".delta").c_str());
    }
    /// reads NAME.f64, NAME.tail.f64, NAME.delta
    void read(const std::string& stem) {
        auto raw = [&](const std::string& p, std::vector<double>& v, bool must) {
            FILE* f = fopen(p.c_str(), "rb");
            if (!f) { if (must) throw Rejected("cannot read " + p); return; }
            fseek(f, 0, SEEK_END);
            long len = ftell(f);
            rewind(f);
            bool ok = len == long(8 * size()) && fread(v.data(), 8, size(), f) == size();
            fclose(f);
            if (!ok) throw Rejected(p + " holds " + std::to_string(len / 8) + " doubles, expected " + std::to_string(size()));
            for (double d : v) if (!std::isfinite(d)) throw Rejected(p + " holds a value that is not finite");
        };
        raw(stem + ".f64", a_, true);
        raw(stem + ".tail.f64", b_, false);
        for (size_t k = 0; k < size(); k++) if (b_[k] != 0 && a_[k] + b_[k] != a_[k]) set(k, from_dd(a_[k], b_[k]));
        if (FILE* f = fopen((stem + ".delta").c_str(), "r")) {
            char* line = nullptr;
            size_t cap = 0;
            while (getline(&line, &cap, f) > 0) {
                char* e;
                size_t k = strtoull(line, &e, 10);
                mpq_class q;
                if (e == line || k >= size() || q.set_str(std::string(e + strspn(e, " "), strcspn(e + strspn(e, " "), "\n")), 10)) throw Rejected("bad line in " + stem + ".delta");
                q.canonicalize();
                set(k, q);
            }
            free(line);
            fclose(f);
        }
    }
};

inline std::vector<double> read_f64(const std::string& p, size_t n) {
    std::vector<double> v(n);
    FILE* f = fopen(p.c_str(), "rb");
    if (!f) throw Rejected("cannot read " + p);
    fseek(f, 0, SEEK_END);
    long len = ftell(f);
    rewind(f);
    bool ok = len == long(8 * n) && fread(v.data(), 8, n, f) == n;
    fclose(f);
    if (!ok) throw Rejected(p + " holds " + std::to_string(len / 8) + " doubles, expected " + std::to_string(n));
    for (double d : v) if (!std::isfinite(d)) throw Rejected(p + " holds a value that is not finite");
    return v;
}

constexpr double ULP = 2.3e-16;
/// sum of coefficient * entry in binary64 with a bound for the total error
struct Approx {
    double v, err;
};
inline Approx approx_dot(const Literals& L, const Sparse& G, u32 g, const Point& z) {
    double s = 0, w = 0;
    for (u64 p = G.start[g]; p < G.start[g + 1]; p++) {
        double t = L.near[G.val[p]] * z.near(G.idx[p]);
        s += t, w += std::fabs(t);
    }
    return {s, w * ULP * double(G.start[g + 1] - G.start[g] + 8) + 1e-290};
}
inline void exact_dot(Acc& acc, const Sparse& G, u32 g, const Point& z) {
    for (u64 p = G.start[g]; p < G.start[g + 1]; p++) if (!z.zero(G.idx[p])) z.mul_into(acc, G.val[p], G.idx[p]);
}

struct DualValue {
    u64 bad_rows = 0, bad_cols = 0;  // sign failures on an infinite side
    std::vector<u32> cols;           // the first failing columns
    double worst = 0;
    mpq_class D, norm1;              // D is a bound only if both counts are 0
};
/// exact value of prices y. with_cost = false gives the Farkas value.
inline DualValue dual_value(const Model& M, const Point& y, bool with_cost, int threads) {
    struct Part { Acc d, q; u64 br = 0, bc = 0; std::vector<u32> cols; double worst = 0; };
    std::vector<Part> P(std::max(1, threads));
    const Literals& L = M.lit;
    parallel_for(M.m(), threads, 1 << 14, [&](size_t lo, size_t hi, int t) {
        Part& p = P[t];
        for (size_t i = lo; i < hi; i++) {
            int s = y.sign(i);
            if (!s) continue;
            Id b = s > 0 ? M.rl[i] : M.ru[i];
            if (b == NOID) { p.br++, p.worst = std::max(p.worst, std::fabs(y.near(i))); continue; }
            y.mul_into(p.d, b, i);
            p.q.add(abs(y.get(i)));
        }
    });
    parallel_for(M.n(), threads, 1 << 12, [&](size_t lo, size_t hi, int t) {
        Part& p = P[t];
        Acc acc;
        mpq_class r;
        for (size_t j = lo; j < hi; j++) {
            Id c = with_cost ? M.cost[j] : 0, l = M.cl[j], u = M.cu[j];
            Approx a = approx_dot(L, M.A, u32(j), y);
            double v = L.near[c] - a.v, e = a.err + std::fabs(L.near[c]) * ULP;
            if (v > e && l == 0) continue;
            if (v < -e && u == 0) continue;
            if (l == 0 && u == 0) continue;
            acc.clear();
            exact_dot(acc, M.A, u32(j), y);
            acc.get(r);
            r = L.value[c] - r;
            int s = sgn(r);
            if (!s) continue;
            Id b = s > 0 ? l : u;
            if (b == NOID) { p.bc++, p.worst = std::max(p.worst, std::fabs(r.get_d())); if (p.cols.size() < 1000) p.cols.push_back(u32(j)); continue; }
            p.d.add(r, L.value[b]);
        }
    });
    DualValue o;
    if (with_cost) o.D = M.offset;
    mpq_class v;
    for (auto& p : P) {
        o.bad_rows += p.br, o.bad_cols += p.bc, o.worst = std::max(o.worst, p.worst);
        o.cols.insert(o.cols.end(), p.cols.begin(), p.cols.end());
        p.d.get(v), o.D += v;
        p.q.get(v), o.norm1 += v;
    }
    std::sort(o.cols.begin(), o.cols.end());
    return o;
}

struct PrimalValue {
    u64 bad_rows = 0, bad_cols = 0;
    u32 worst_row = NOID;
    mpq_class eps;  // largest row violation
    mpq_class P;
};
inline PrimalValue primal_value(const Model& M, const Sparse& R, const Point& x, int threads) {
    struct Part { Acc c; u64 br = 0, bc = 0; u32 wr = NOID; mpq_class e; };
    std::vector<Part> P(std::max(1, threads));
    const Literals& L = M.lit;
    parallel_for(M.n(), threads, 1 << 14, [&](size_t lo, size_t hi, int t) {
        for (size_t j = lo; j < hi; j++) {
            if (M.cost[j] && !x.zero(j)) x.mul_into(P[t].c, M.cost[j], j);
            P[t].bc += (M.cl[j] != NOID && x.cmp_lit(j, M.cl[j]) < 0) || (M.cu[j] != NOID && x.cmp_lit(j, M.cu[j]) > 0);
        }
    });
    parallel_for(M.m(), threads, 1 << 12, [&](size_t lo, size_t hi, int t) {
        Part& p = P[t];
        Acc acc;
        mpq_class a, d;
        for (size_t i = lo; i < hi; i++) {
            Id l = M.rl[i], u = M.ru[i];
            Approx v = approx_dot(L, R, u32(i), x);
            double el = l == NOID ? 0 : v.err + std::fabs(L.near[l]) * ULP, eu = u == NOID ? 0 : v.err + std::fabs(L.near[u]) * ULP;
            if ((l == NOID || v.v - L.near[l] > el) && (u == NOID || L.near[u] - v.v > eu)) continue;
            acc.clear();
            exact_dot(acc, R, u32(i), x);
            acc.get(a);
            if (l != NOID && a < L.value[l]) d = L.value[l] - a;
            else if (u != NOID && a > L.value[u]) d = a - L.value[u];
            else continue;
            p.br++;
            if (d > p.e || (d == p.e && u32(i) < p.wr)) p.e = d, p.wr = u32(i);
        }
    });
    PrimalValue o;
    o.P = M.offset;
    mpq_class v;
    for (auto& p : P) {
        o.bad_rows += p.br, o.bad_cols += p.bc;
        if (p.br && (p.e > o.eps || (p.e == o.eps && p.wr < o.worst_row))) o.eps = p.e, o.worst_row = p.wr;
        p.c.get(v), o.P += v;
    }
    return o;
}
}  // namespace excert
