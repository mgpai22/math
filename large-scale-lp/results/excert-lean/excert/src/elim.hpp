// Exact solution of a set of equalities G_g z = side_g by moving a few entries of z.
// 1. peel: an entry that occurs in one remaining equality is the pivot of that equality;
// 2. core: Markowitz elimination on (residue mod 2^61-1, binary64) pairs. The residue decides what is zero, the
//    double decides what is small. No coefficient grows;
// 3. the core system is solved over the rationals by p-adic lifting with these factors, block by block, and the
//    result is reconstructed with the least number of digits;
// 4. back substitution through the peeled equalities in exact arithmetic;
// 5. where that substitution amplifies errors (chains of a discretised differential equation do), the residual is first
//    made so small that the amplified change does not matter: a second, well-conditioned choice of pivots and refinement
//    in fixed point with as many bits as the amplification asks for.
#pragma once
#include <chrono>
#include <numeric>
#include "witness.hpp"

namespace excert {
struct Limits {
    u32 core_max = 3000000;      // rows of the core
    u64 fill_max = 300000000;    // entries of the factors and of the active matrix together
    u64 bits_max = 400000;       // numerator plus denominator of one pivot value
    u64 total_bits_max = u64(1) << 36;  // all pivot values together
    double near = 1e-9;          // an entry this close to a bound sits on it
    double pivot = 0.1;          // least pivot relative to the largest entry of its row
    double seconds = 3600;       // wall time of one elimination
    int releases = 60;           // rounds in which entries leave a bound because hard rows contradict each other
    int threads = 1;
    int blend_rounds = 5;        // rounds of blend() that turn rows without slack into equalities
};
template <class... T> void trace(const char* f, T... v) {  // progress on stderr if EXCERT_TRACE is set
    static const bool on = getenv("EXCERT_TRACE") != nullptr;
    static const auto t0 = std::chrono::steady_clock::now();
    if (!on) return;
    fprintf(stderr, "[core %8.1fs] ", std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    fprintf(stderr, f, v...), fputc('\n', stderr);
}
inline void trace(const char* f) { trace("%s", f); }
inline double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
inline size_t bits(const mpz_class& z) { return z == 0 ? 0 : mpz_sizeinbase(z.get_mpz_t(), 2); }

/// n / d = c mod M, with the first partial quotient of at least 2^guard as the proof of a good pair
inline bool rational_from_residue(const mpz_class& c, const mpz_class& M, unsigned guard, mpz_class& n, mpz_class& d) {
    mpz_class r0 = M, r1 = c < 0 ? mpz_class(c + M) : c, t0 = 0, t1 = 1, q, a, b;
    while (r1 != 0) {
        size_t nb = bits(r0);
        if (nb > 64 && bits(r1) + 30 > nb) {
            mpz_fdiv_q_2exp(q.get_mpz_t(), r0.get_mpz_t(), nb - 62);
            i64 x = q.get_si();
            mpz_fdiv_q_2exp(q.get_mpz_t(), r1.get_mpz_t(), nb - 62);
            i64 y = q.get_si(), A = 1, B = 0, C = 0, D = 1;
            while (y + C != 0 && y + D != 0) {
                i64 k = (x + A) / (y + C);
                if (k != (x + B) / (y + D)) break;
                i64 T = A - k * C, U = B - k * D;
                if (std::llabs(T) > (1ll << 31) || std::llabs(U) > (1ll << 31)) break;
                A = C, C = T, B = D, D = U;
                T = x - k * y, x = y, y = T;
            }
            if (B) {
                a = r0 * A, a += r1 * B, b = r0 * C, b += r1 * D;
                swap(r0, a), swap(r1, b);
                a = t0 * A, a += t1 * B, b = t0 * C, b += t1 * D;
                swap(t0, a), swap(t1, b);
                continue;
            }
        }
        mpz_fdiv_qr(q.get_mpz_t(), a.get_mpz_t(), r0.get_mpz_t(), r1.get_mpz_t());
        if (bits(q) > guard) { n = r1, d = t1; if (d < 0) n = -n, d = -d; return true; }
        swap(r0, r1), swap(r1, a);
        a = t0 - q * t1;
        swap(t0, t1), swap(t1, a);
    }
    if (c == 0) { n = 0, d = 1; return true; }
    return false;
}

struct IntRows {  // integer matrix, 64-bit entries with an escape for longer ones
    std::vector<u64> start{0};
    std::vector<u32> idx;
    std::vector<i64> val;
    std::vector<std::pair<u64, mpz_class>> big;  // position, value
    std::vector<uint8_t> has_big;
    size_t rows() const { return start.size() - 1; }
};

/// exact solution of N x = rhs / R. solve(v) replaces v (residues) by the solution modulo p. x is returned over R.
template <class Solve>
bool lift_padic(const IntRows& N, std::vector<mpz_class> rho, const mpz_class& R, Solve solve, u64 bits_max, std::vector<mpq_class>& x, u64& digits, double deadline) {
    const size_t n = N.rows();
    constexpr unsigned GUARD = 48;
    const std::vector<mpz_class> rhs = rho;
    std::vector<std::vector<i64>> dig;
    std::vector<u64> v(n);
    std::vector<i64> d(n);
    mpz_class t, hi;
    x.assign(n, mpq_class());
    size_t next = 3, first = 0;
    const mpz_class P = (mpz_class(1) << 61) - 1;
    auto value = [&](size_t i, mpz_class& X) {  // base p -> integer, divide and conquer
        auto rec = [&](auto& self, size_t a, size_t b, mpz_class& out, mpz_class& pw) -> void {
            if (b - a <= 24) {
                out = 0, pw = 1;
                for (size_t k = b; k-- > a;) { mpz_mul_ui(out.get_mpz_t(), out.get_mpz_t(), P61); if (dig[k][i] >= 0) out += (unsigned long)dig[k][i]; else out -= (unsigned long)-dig[k][i]; }
                mpz_pow_ui(pw.get_mpz_t(), P.get_mpz_t(), b - a);
                return;
            }
            size_t m = (a + b) / 2;
            mpz_class o2, p2;
            self(self, a, m, out, pw);
            self(self, m, b, o2, p2);
            o2 *= pw, out += o2, pw *= p2;
        };
        mpz_class pw;
        rec(rec, 0, dig.size(), X, pw);
    };
    for (;;) {
        bool zero = true;
        for (auto& r : rho) if (r != 0) { zero = false; break; }
        if (zero) {
            for (size_t i = 0; i < n; i++) { value(i, t); x[i] = mpq_class(t, R); x[i].canonicalize(); }
            digits = dig.size();
            return true;
        }
        if (dig.size() == next) {
            next = next + next / 2 + 1;
            mpz_class M, X, c, num, den, D = 1;
            mpz_pow_ui(M.get_mpz_t(), P.get_mpz_t(), dig.size());
            const size_t mb = bits(M);
            mpz_class half = M / 2;
            bool ok = true;
            for (size_t q = 0; ok && q < n; q++) {
                size_t i = q == 0 ? first : q <= first ? q - 1 : q;  // the entry that failed last time comes first
                value(i, X);
                bool got = false;
                for (int pass = 0; pass < 2 && !got; pass++) {
                    if (pass) { if (D == 1) break; D = 1; }
                    if (D == 1) c = X;
                    else {
                        c = X * D;
                        mpz_fdiv_r(c.get_mpz_t(), c.get_mpz_t(), M.get_mpz_t());
                        if (c > half) c -= M;
                    }
                    if (bits(c) + bits(D) + GUARD < mb) { x[i] = mpq_class(c, D * R); got = true; }
                    else if (rational_from_residue(c, M, GUARD, num, den)) {
                        D *= den;
                        x[i] = mpq_class(num, D * R);
                        got = true;
                        if (3 * bits(D) > mb) D = 1;
                    }
                }
                if (!got) { ok = false, first = i; break; }
                x[i].canonicalize();
            }
            if (ok) {  // test N x = rhs / R modulo a second prime
                // A prime that divides a denominator cannot test it, so the first prime that divides none of them is taken
                static constexpr u64 TOP = u64(1) << 62, PRIMES[] = {TOP - 57, TOP - 87, TOP - 117, TOP - 143};
                std::vector<u64> xr(n);
                u64 Q = 0, ri = 0;
                for (u64 p : PRIMES) {
                    bool fits = (ri = mpz_fdiv_ui(R.get_mpz_t(), p)) != 0;
                    for (size_t i = 0; fits && i < n; i++) fits = (xr[i] = mpz_fdiv_ui(x[i].get_den_mpz_t(), p)) != 0;
                    if (fits) { Q = p; break; }
                }
                ok = Q != 0;  // otherwise nothing was tested, and more digits are computed
                auto mulq = [&](u64 a, u64 b) { return u64(u128(a) * b % Q); };
                auto invq = [&](u64 a) { u64 r = 1; for (u64 e = Q - 2; e; e >>= 1, a = mulq(a, a)) if (e & 1) r = mulq(r, a); return r; };
                if (ok) {
                    for (size_t i = 0; i < n; i++) xr[i] = mulq(mpz_fdiv_ui(x[i].get_num_mpz_t(), Q), invq(xr[i]));
                    ri = invq(ri);
                }
                size_t bp = 0;
                for (size_t i = 0; ok && i < n; i++) {
                    u64 s = 0;
                    for (u64 p = N.start[i]; p < N.start[i + 1]; p++) {
                        u64 a = N.val[p] >= 0 ? u64(N.val[p]) % Q : Q - u64(-N.val[p]) % Q;
                        if (N.has_big[i]) { while (bp < N.big.size() && N.big[bp].first < p) bp++; if (bp < N.big.size() && N.big[bp].first == p) a = mpz_fdiv_ui(N.big[bp].second.get_mpz_t(), Q); }
                        s = u64((u128(a) * xr[N.idx[p]] + s) % Q);
                    }
                    ok = s == mulq(mpz_fdiv_ui(rhs[i].get_mpz_t(), Q), ri);
                }
                if (ok) { digits = dig.size(); return true; }
                first = 0;
            }
            if (dig.size() * 61 > bits_max + 64) return false;
            if (now() > deadline) return false;
        }
        for (size_t i = 0; i < n; i++) v[i] = mpz_fdiv_ui(rho[i].get_mpz_t(), P61);
        solve(v);
        for (size_t i = 0; i < n; i++) d[i] = v[i] > P61 / 2 ? i64(v[i]) - i64(P61) : i64(v[i]);
        size_t bp = 0;
        for (size_t i = 0; i < n; i++) {
            u128 lo = 0;
            i128 h = 0;
            for (u64 p = N.start[i]; p < N.start[i + 1]; p++) {
                i128 w = i128(N.val[p]) * d[N.idx[p]];
                lo += u64(w), h += i64(w >> 64);
            }
            if (N.has_big[i])
                for (; bp < N.big.size() && N.big[bp].first < N.start[i + 1]; bp++) {
                    mpz_mul_si(t.get_mpz_t(), N.big[bp].second.get_mpz_t(), d[N.idx[N.big[bp].first]]);
                    rho[i] -= t;
                }
            h += i128(lo >> 64);
            if (h || u64(lo)) {
                bool neg = h < 0;
                u128 ah = neg ? -u128(h) : u128(h);
                hi = (unsigned long)(ah >> 64);
                hi <<= 64;
                hi += (unsigned long)ah;
                if (neg) hi = -hi;
                hi <<= 64;
                hi += (unsigned long)u64(lo);
                rho[i] -= hi;
            }
            if (rho[i] != 0) mpz_divexact_ui(rho[i].get_mpz_t(), rho[i].get_mpz_t(), P61);
        }
        dig.push_back(d);
    }
}

class CoreLU {
public:
    struct Ent { u32 c; double d; u64 r; };
    struct Fac { u32 t; u64 r; };
    std::vector<std::pair<u32, u32>> piv;  // (row, column) per step
    std::vector<u32> dependent;            // rows that became empty
    std::vector<u32> cstep, rstep;         // step of a column / row, NOID if none
    u64 fill = 0;
    std::vector<u64> ls{0}, us{0};
    std::vector<Fac> L, U;
    std::vector<u64> pinv;
    std::vector<double> Ld, Ud, pd;  // the same factors in binary64, if asked for

    void factor(std::vector<std::vector<Ent>>& R, u32 nc, const std::vector<uint8_t>& hard, const Limits& lim, double threshold, bool keep_double = false) {
        const u32 nr = u32(R.size());
        const double deadline = now() + lim.seconds;
        std::vector<u32> cc(nc, 0), nxt(nr, NOID), prv(nr, NOID), head(64, NOID), stamp(nr, NOID);
        std::vector<std::vector<u32>> cl(nc);
        std::vector<uint8_t> st(nr, 0);  // 1 in the lists, 2 finished
        u64 active = 0;
        for (u32 i = 0; i < nr; i++) for (auto& e : R[i]) cc[e.c]++, active++;
        for (u32 c = 0; c < nc; c++) cl[c].reserve(cc[c]);
        for (u32 i = 0; i < nr; i++) for (auto& e : R[i]) cl[e.c].push_back(i);
        size_t mn = 1;
        auto link = [&](u32 i) {
            size_t k = R[i].size();
            if (k >= head.size()) head.resize(std::max(k + 1, 2 * head.size()), NOID);
            nxt[i] = head[k], prv[i] = NOID;
            if (head[k] != NOID) prv[head[k]] = i;
            head[k] = i, st[i] = 1, mn = std::min(mn, k);
        };
        auto unlink = [&](u32 i, size_t k) {
            if (prv[i] != NOID) nxt[prv[i]] = nxt[i]; else head[k] = nxt[i];
            if (nxt[i] != NOID) prv[nxt[i]] = prv[i];
            st[i] = 0;
        };
        auto drop = [&](u32 i) { st[i] = 2, dependent.push_back(i); };
        for (u32 i = 0; i < nr; i++) { if (R[i].empty()) drop(i); else if (hard[i]) link(i); }
        bool soft = false;
        std::vector<u32> pos(nc, 0), mark, tmp;
        std::vector<Ent> P;
        std::vector<std::vector<Ent>> Ur;
        std::vector<std::vector<std::pair<u32, u64>>> Lr;
        std::vector<std::vector<double>> Lrd;
        u64 stored = 0;
        for (u64 steps = 0;; steps++) {
            while (mn < head.size() && head[mn] == NOID) mn++;
            if (mn == head.size()) {
                if (soft) break;
                soft = true, mn = 1;
                for (u32 i = 0; i < nr; i++) if (!hard[i] && st[i] == 0) link(i);
                continue;
            }
            u32 bg = NOID, bi = 0;
            double bm = DINF, bq = 0;
            int seen = 0;
            for (size_t k = mn; k < head.size() && seen < 4 && bm > double(k - 1) * double(k - 1); k++)
                for (u32 i = head[k]; i != NOID && seen < 4; i = nxt[i], seen++) {
                    double top = 0;
                    for (auto& e : R[i]) top = std::max(top, std::fabs(e.d));
                    for (u32 q = 0; q < R[i].size(); q++) {
                        const Ent& e = R[i][q];
                        double a = std::fabs(e.d);
                        if (!(a >= threshold * top) || !e.r) continue;
                        double m = double(k - 1) * double(cc[e.c] - 1), w = a == 1 ? 2 : top > 0 ? a / top : 1;
                        if (m < bm || (m == bm && w > bq)) bm = m, bq = w, bg = i, bi = q;
                    }
                    if (bm == 0) break;
                }
            if (bg == NOID) throw CoreLimit("no usable pivot (a coefficient is divisible by 2^61-1)");
            unlink(bg, R[bg].size());
            st[bg] = 2;
            P.swap(R[bg]);
            std::vector<Ent>().swap(R[bg]);
            const Ent pv = P[bi];
            P[bi] = P.back(), P.pop_back();
            active -= P.size() + 1;
            cc[pv.c]--;
            for (u32 q = 0; q < P.size(); q++) cc[P[q].c]--, pos[P[q].c] = q + 1;
            piv.push_back({bg, pv.c});
            const u64 iv = inv61(pv.r);
            pinv.push_back(iv);
            Lr.emplace_back();
            if (keep_double) pd.push_back(pv.d), Lrd.emplace_back();
            if (cc[pv.c]) {
                mark.assign(P.size(), 0);
                u32 round = 0;
                for (u32 h : cl[pv.c]) {
                    if (st[h] == 2 || stamp[h] == steps) continue;
                    stamp[h] = u32(steps);
                    auto& H = R[h];
                    size_t q = 0;
                    while (q < H.size() && H[q].c != pv.c) q++;
                    if (q == H.size()) continue;
                    const size_t old = H.size();
                    const u64 f = mul61(H[q].r, iv);
                    const double fd = H[q].d / pv.d;
                    Lr.back().push_back({h, f});
                    if (keep_double) Lrd.back().push_back(fd);
                    H[q] = H.back(), H.pop_back();
                    round++;
                    for (size_t k = 0; k < H.size();) {
                        u32 at = pos[H[k].c];
                        if (at) {
                            const Ent& e = P[at - 1];
                            mark[at - 1] = round;
                            H[k].r = sub61(H[k].r, mul61(f, e.r));
                            H[k].d -= fd * e.d;
                            if (!H[k].r) { cc[H[k].c]--; H[k] = H.back(), H.pop_back(); continue; }
                        }
                        k++;
                    }
                    for (size_t k = 0; k < P.size(); k++)
                        if (mark[k] != round) {
                            H.push_back({P[k].c, -fd * P[k].d, neg61(mul61(f, P[k].r))});
                            cc[P[k].c]++, cl[P[k].c].push_back(h);
                        }
                    active += H.size(), active -= old;
                    if (st[h] == 1) unlink(h, old), H.empty() ? drop(h) : link(h);
                    else if (H.empty()) drop(h);
                }
                stored += Lr.back().size();
            }
            std::vector<u32>().swap(cl[pv.c]);
            for (auto& e : P) pos[e.c] = 0;
            stored += P.size();
            Ur.push_back(P);
            P.clear();
            fill = std::max(fill, active + stored);
            if (fill > lim.fill_max) throw CoreLimit("elimination: more than " + std::to_string(lim.fill_max) + " entries after " + std::to_string(piv.size()) + " of " + std::to_string(nr) + " pivots, shortest row left " + std::to_string(mn));
            if (!(steps & 255) && now() > deadline) throw CoreLimit("elimination: time limit after " + std::to_string(piv.size()) + " of " + std::to_string(nr) + " pivots");
        }
        const u32 n = u32(piv.size());
        cstep.assign(nc, NOID), rstep.assign(nr, NOID);
        for (u32 s = 0; s < n; s++) rstep[piv[s].first] = s, cstep[piv[s].second] = s;
        for (u32 s = 0; s < n; s++) {
            for (size_t k = 0; k < Lr[s].size(); k++) {
                if (rstep[Lr[s][k].first] == NOID) continue;
                L.push_back({rstep[Lr[s][k].first], Lr[s][k].second});
                if (keep_double) Ld.push_back(Lrd[s][k]);
            }
            for (auto& e : Ur[s]) if (cstep[e.c] != NOID) { U.push_back({cstep[e.c], e.r}); if (keep_double) Ud.push_back(e.d); }
            std::vector<Ent>().swap(Ur[s]);
            ls.push_back(L.size()), us.push_back(U.size());
        }
    }
    size_t size() const { return piv.size(); }
    /// B x = v in binary64, v and x by step
    void solve_double(std::vector<double>& v) const {
        for (size_t s = 0; s < size(); s++) {
            double a = v[s];
            if (a != 0) for (u64 p = ls[s]; p < ls[s + 1]; p++) v[L[p].t] -= Ld[p] * a;
        }
        for (size_t s = size(); s-- > 0;) {
            double a = v[s];
            for (u64 p = us[s]; p < us[s + 1]; p++) a -= Ud[p] * v[U[p].t];
            v[s] = a / pd[s];
        }
    }
    /// B x = v on the steps list (ascending); v and x are indexed by position in the list through `at`
    void solve(const std::vector<u32>& list, const std::vector<u32>& at, std::vector<u64>& v) const {
        for (size_t q = 0; q < list.size(); q++) {
            u64 a = v[q];
            if (!a) continue;
            for (u64 p = ls[list[q]]; p < ls[list[q] + 1]; p++) { u64& w = v[at[L[p].t]]; w = sub61(w, mul61(L[p].r, a)); }
        }
        for (size_t q = list.size(); q-- > 0;) {
            u32 s = list[q];
            u128 acc = 0;
            int k = 0;
            for (u64 p = us[s]; p < us[s + 1]; p++) { acc += u128(U[p].r) * v[at[U[p].t]]; if (++k == 32) acc = red61(acc), k = 0; }
            v[q] = mul61(sub61(v[q], red61(acc)), pinv[s]);
        }
    }
    void solve_transposed(const std::vector<u32>& list, const std::vector<u32>& at, std::vector<u64>& v) const {
        for (size_t q = 0; q < list.size(); q++) {
            u32 s = list[q];
            u64 a = v[q] = mul61(v[q], pinv[s]);
            if (!a) continue;
            for (u64 p = us[s]; p < us[s + 1]; p++) { u64& w = v[at[U[p].t]]; w = sub61(w, mul61(U[p].r, a)); }
        }
        for (size_t q = list.size(); q-- > 0;) {
            u32 s = list[q];
            u128 acc = 0;
            int k = 0;
            for (u64 p = ls[s]; p < ls[s + 1]; p++) { acc += u128(L[p].r) * v[at[L[p].t]]; if (++k == 32) acc = red61(acc), k = 0; }
            v[q] = sub61(v[q], red61(acc));
        }
    }
};

/// { glo <= G z <= ghi, zlo <= z <= zhi }. GT is the transpose of G.
struct System {
    const Literals& L;
    const Sparse &G, &GT;
    const std::vector<Id>&glo, &ghi, &zlo, &zhi;
    const std::vector<Id>*pin_lo = nullptr, *pin_hi = nullptr;  // value of a row without slack, where that is not the side itself
    u32 m() const { return u32(glo.size()); }
    u32 n() const { return u32(zlo.size()); }
};

struct Inconsistent {
    u32 row;
    mpq_class r;                                    // 0 = r is left after the elimination
    std::vector<std::pair<u32, mpq_class>> lambda;  // the row is this combination of other hard rows on every candidate entry
};

class Snapper {
    const System& S;
    const Limits& lim;
    const std::vector<uint8_t>& kind;  // per row: 0 not imposed, 1 hard, 2 soft
    const std::vector<Id>& side;
    std::vector<std::pair<u32, u32>> peel;  // (row, position in G)
    std::vector<u32> crow;                  // rows of the core
    std::vector<u32> ccol;                  // columns of the core
    std::vector<u32> cnum;                  // column -> core number
    CoreLU lu;
    std::vector<std::vector<u32>> comp;     // steps per connected block
    std::vector<u32> at;                    // step -> position in its block

    static IntRows integer_rows(const System& S, const CoreLU& lu, const std::vector<u32>& crow, const std::vector<u32>& cnum, const std::vector<u32>& list, const std::vector<u32>& at, std::vector<mpq_class>& sc) {
        IntRows N;
        sc.clear();
        mpz_class t;
        for (u32 s : list) {
            u32 g = crow[lu.piv[s].first];
            int e2 = INT32_MAX;
            unsigned e5 = 0;
            auto each = [&](auto f) {
                for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) {
                    u32 c = cnum[S.G.idx[p]];
                    if (c != NOID && lu.cstep[c] != NOID) f(at[lu.cstep[c]], S.L.parts[S.G.val[p]]);
                }
            };
            each([&](u32, const Parts& a) { e2 = std::min(e2, a.e2), e5 = std::max(e5, a.e5); });
            bool big = false;
            each([&](u32 k, const Parts& a) {
                N.idx.push_back(k);
                t = a.num;
                if (a.e5 != e5) t *= pow5(e5 - a.e5);
                t <<= (a.e2 - e2);
                if (bits(t) <= 62) N.val.push_back(t.get_si());
                else N.big.push_back({N.val.size(), t}), N.val.push_back(0), big = true;
            });
            N.has_big.push_back(big);
            N.start.push_back(N.idx.size());
            mpq_class q(pow5(e5));
            if (e2 >= 0) q /= mpq_class(mpz_class(1) << e2); else q *= mpq_class(mpz_class(1) << -e2);
            sc.push_back(q);
        }
        return N;
    }
    static IntRows flip(const IntRows& N) {
        IntRows T;
        size_t n = N.rows();
        T.start.assign(n + 1, 0);
        for (u32 c : N.idx) T.start[c + 1]++;
        for (size_t i = 0; i < n; i++) T.start[i + 1] += T.start[i];
        T.idx.resize(N.idx.size()), T.val.resize(N.idx.size()), T.has_big.assign(n, 0);
        std::vector<u64> pos(T.start.begin(), T.start.end() - 1);
        std::map<u64, const mpz_class*> b;
        for (auto& [p, z] : N.big) b[p] = &z;
        for (size_t i = 0; i < n; i++)
            for (u64 p = N.start[i]; p < N.start[i + 1]; p++) {
                u64 q = pos[N.idx[p]]++;
                T.idx[q] = u32(i), T.val[q] = N.val[p];
                auto it = b.find(p);
                if (it != b.end()) T.big.push_back({q, *it->second}), T.has_big[N.idx[p]] = 1;
            }
        std::sort(T.big.begin(), T.big.end(), [](auto& x, auto& y) { return x.first < y.first; });
        return T;
    }
    mpq_class residual(u32 g, const Point& z) const {
        Acc acc;
        exact_dot(acc, S.G, g, z);
        acc.sub(S.L.parts[side[g]]);
        mpq_class r;
        acc.get(r);
        return -r;
    }
    double deadline;

    // ---- refinement for peels that amplify
    const std::vector<uint8_t>& cand_;
    double growth2 = 0;  // log2 of the amplification of a unit residual by the back substitution
    struct Stable { std::vector<u32> rows, cols, num; CoreLU lu; IntRows N; std::vector<mpz_class> scale; bool ready = false; } sb;
    void estimate_growth() {
        std::vector<long double> w(S.n(), 0);
        long double top = 0;
        for (size_t q = peel.size(); q-- > 0;) {
            auto [g, off] = peel[q];
            u64 at = S.G.start[g] + off;
            long double s = splitmix(g) & 1 ? 1 : -1;
            for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) if (p != at && w[S.G.idx[p]] != 0) s -= (long double)S.L.near[S.G.val[p]] * w[S.G.idx[p]];
            s /= S.L.near[S.G.val[at]];
            w[S.G.idx[at]] = s;
            top = std::max(top, std::fabs(s));
        }
        growth2 = top > 0 ? (std::isfinite(top) ? double(std::log2(top)) : 1e9) : 0;
    }
    void build_stable() {
        sb.ready = true;
        for (u32 g = 0; g < S.m(); g++) if (kind[g]) sb.rows.push_back(g);
        sb.num.assign(S.n(), NOID);
        std::vector<std::vector<CoreLU::Ent>> R(sb.rows.size());
        for (u32 i = 0; i < sb.rows.size(); i++)
            for (u64 p = S.G.start[sb.rows[i]]; p < S.G.start[sb.rows[i] + 1]; p++) {
                u32 k = S.G.idx[p];
                if (!cand_[k]) continue;
                if (sb.num[k] == NOID) sb.num[k] = u32(sb.cols.size()), sb.cols.push_back(k);
                R[i].push_back({sb.num[k], S.L.near[S.G.val[p]], S.L.res[S.G.val[p]]});
            }
        sb.lu.factor(R, u32(sb.cols.size()), std::vector<uint8_t>(sb.rows.size(), 1), lim, 0.9, true);
        // integer rows over every candidate, in fixed point
        mpz_class t;
        for (u32 g : sb.rows) {
            int e2 = INT32_MAX;
            unsigned e5 = 0;
            bool big = false;
            for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) if (cand_[S.G.idx[p]]) { const Parts& a = S.L.parts[S.G.val[p]]; e2 = std::min(e2, a.e2), e5 = std::max(e5, a.e5); }
            if (e2 == INT32_MAX) e2 = 0;
            e2 = std::min(e2, 0);
            for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) {
                if (!cand_[S.G.idx[p]]) continue;
                const Parts& a = S.L.parts[S.G.val[p]];
                t = a.num * pow5(e5 - a.e5);
                t <<= (a.e2 - e2);
                sb.N.idx.push_back(sb.num[S.G.idx[p]]);
                if (bits(t) <= 62) sb.N.val.push_back(t.get_si());
                else sb.N.big.push_back({sb.N.val.size(), t}), sb.N.val.push_back(0), big = true;
            }
            sb.N.has_big.push_back(big), sb.N.start.push_back(sb.N.idx.size());
            sb.scale.push_back(pow5(e5) << -e2);
        }
    }
    /// makes the residual of every imposed row so small that the back substitution moves nothing visibly
    void refine(Point& z) {
        const double want = growth2 + 80;
        if (want > 60000) throw CoreLimit("peel amplifies by 2^" + std::to_string(growth2));
        if (!sb.ready) build_stable();
        const unsigned long q = (unsigned long)want + 40;
        const size_t nr = sb.rows.size(), nc = sb.cols.size();
        std::vector<mpz_class> Z(nc), R(nr);
        for (size_t c = 0; c < nc; c++) { mpq_class v = z.get(sb.cols[c]); Z[c] = v.get_num() << q; mpz_fdiv_q(Z[c].get_mpz_t(), Z[c].get_mpz_t(), v.get_den_mpz_t()); }
        std::vector<uint8_t> moved(nc, 0);
        parallel_for(nr, lim.threads, 1 << 10, [&](size_t a, size_t b, int) {  // scale * (side - fixed part) in fixed point
            Acc acc;
            mpq_class v;
            for (size_t i = a; i < b; i++) {
                u32 g = sb.rows[i];
                acc.clear();
                for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) if (!cand_[S.G.idx[p]] && !z.zero(S.G.idx[p])) z.mul_into(acc, S.G.val[p], S.G.idx[p]);
                acc.get(v);
                v = (S.L.value[side[g]] - v) * sb.scale[i];
                R[i] = v.get_num() << q;
                mpz_fdiv_q(R[i].get_mpz_t(), R[i].get_mpz_t(), v.get_den_mpz_t());
                size_t bp = 0;
                if (sb.N.has_big[i]) bp = std::lower_bound(sb.N.big.begin(), sb.N.big.end(), sb.N.start[i], [](auto& x, u64 y) { return x.first < y; }) - sb.N.big.begin();
                for (u64 p = sb.N.start[i]; p < sb.N.start[i + 1]; p++) {
                    if (sb.N.has_big[i] && bp < sb.N.big.size() && sb.N.big[bp].first == p) R[i] -= sb.N.big[bp++].second * Z[sb.N.idx[p]];
                    else { i64 c = sb.N.val[p]; if (c >= 0) mpz_submul_ui(R[i].get_mpz_t(), Z[sb.N.idx[p]].get_mpz_t(), c); else mpz_addmul_ui(R[i].get_mpz_t(), Z[sb.N.idx[p]].get_mpz_t(), -c); }
                }
            }
        });
        std::vector<double> scale_d(nr), v(sb.lu.size()), dz(nc);
        for (size_t i = 0; i < nr; i++) scale_d[i] = sb.scale[i].get_d();
        double last = 1e300;
        for (st.refinements = 0; st.refinements < 4000; st.refinements++) {
            long top = -(1l << 40);
            for (size_t s = 0; s < sb.lu.size(); s++) if (R[sb.lu.piv[s].first] != 0) { u32 i = sb.lu.piv[s].first; top = std::max(top, long(bits(R[i])) - long(bits(sb.scale[i]))); }
            const double level = double(top) - double(q);  // log2 of the largest residual
            if (top == -(1l << 40) || level < -want) break;
            if (level > last - 4) throw CoreLimit("refinement stalls at a residual of 2^" + std::to_string(level) + ", 2^-" + std::to_string(want) + " is needed");
            last = level;
            for (size_t s = 0; s < sb.lu.size(); s++) {
                u32 i = sb.lu.piv[s].first;
                long e;
                double m = mpz_get_d_2exp(&e, R[i].get_mpz_t());
                v[s] = std::ldexp(m, int(std::max(e - top, -1000l))) / scale_d[i];
            }
            sb.lu.solve_double(v);
            std::vector<std::pair<u32, mpz_class>> step(sb.lu.size());
            std::fill(dz.begin(), dz.end(), 0);
            for (size_t s = 0; s < sb.lu.size(); s++) {  // correction v * 2^top, 53 bits
                u32 c = sb.lu.piv[s].second;
                int e;
                double m = std::frexp(v[s], &e);
                mpz_class& t = step[s].second;
                step[s].first = c;
                if (m == 0) continue;
                t = (long)std::ldexp(m, 53);
                long sh = long(e) - 53 + top;
                if (sh >= 0) t <<= sh; else mpz_fdiv_q_2exp(t.get_mpz_t(), t.get_mpz_t(), -sh);
                Z[c] += t;
                moved[c] = 1;
            }
            std::vector<const mpz_class*> at(nc, nullptr);
            for (auto& [c, t] : step) if (t != 0) at[c] = &t;
            parallel_for(nr, lim.threads, 1 << 10, [&](size_t a, size_t b, int) {
                for (size_t i = a; i < b; i++) {
                    size_t bp = 0;
                    if (sb.N.has_big[i]) bp = std::lower_bound(sb.N.big.begin(), sb.N.big.end(), sb.N.start[i], [](auto& x, u64 y) { return x.first < y; }) - sb.N.big.begin();
                    for (u64 p = sb.N.start[i]; p < sb.N.start[i + 1]; p++) {
                        bool isbig = sb.N.has_big[i] && bp < sb.N.big.size() && sb.N.big[bp].first == p;
                        const mpz_class* d = at[sb.N.idx[p]];
                        if (isbig) { if (d) R[i] -= sb.N.big[bp].second * *d; bp++; }
                        else if (d) { i64 c = sb.N.val[p]; if (c >= 0) mpz_submul_ui(R[i].get_mpz_t(), d->get_mpz_t(), c); else mpz_addmul_ui(R[i].get_mpz_t(), d->get_mpz_t(), -c); }
                    }
                }
            });
        }
        mpq_class w;
        for (size_t c = 0; c < nc; c++) {
            if (!moved[c]) continue;
            w.get_num() = Z[c], w.get_den() = 1, w.get_den() <<= q;
            w.canonicalize();
            z.set(sb.cols[c], w);
        }
    }
public:
    struct Stats { u64 rows = 0, peeled = 0, core = 0, core_cols = 0, pivots = 0, dependent = 0, fill = 0, blocks = 0, largest = 0, digits = 0, moved = 0, refinements = 0; double growth = 0, move = 0, sec_peel = 0, sec_lu = 0, sec_solve = 0; } st;

    bool thinned = false;  // the core was built from a part of its candidate columns

    /// cand[k] != 0: entry k may move. If the core has many more columns than rows, each row brings only its `cap` entries
    /// with the most room, so that the elimination does not carry columns that never become pivots.
    Snapper(const System& s, const Limits& l, const std::vector<uint8_t>& kind_, const std::vector<Id>& side_, const std::vector<uint8_t>& cand, const std::vector<float>& room, u32 cap) : S(s), lim(l), kind(kind_), side(side_), cand_(cand) {
        double t0 = now();
        deadline = t0 + lim.seconds;
        const Sparse &G = S.G, &T = S.GT;
        const u32 m = S.m(), n = S.n();
        std::vector<u32> cnt(n, 0), xr(n, 0);  // xr: exclusive or of the positions' rows, so the last row is known without a search
        parallel_for(n, lim.threads, 1 << 14, [&](size_t a, size_t b, int) {
            for (size_t k = a; k < b; k++)
                if (cand[k]) for (u64 p = T.start[k]; p < T.start[k + 1]; p++) if (kind[T.idx[p]]) cnt[k]++, xr[k] ^= T.idx[p];
        });
        std::vector<float> top(m, 0);
        std::vector<uint8_t> left(m, 0);
        for (u32 g = 0; g < m; g++) {
            if (!kind[g]) continue;
            st.rows++, left[g] = 1;
            double w = 0;
            for (u64 p = G.start[g]; p < G.start[g + 1]; p++) if (cand[G.idx[p]]) w = std::max(w, std::fabs(S.L.near[G.val[p]]));
            top[g] = float(w);
        }
        auto find = [&](u32 g, u32 k) {  // indices of a row increase
            u64 p = std::lower_bound(G.idx.begin() + G.start[g], G.idx.begin() + G.start[g + 1], k) - G.idx.begin();
            return p;
        };
        // order: no small pivots, then short chains (a long chain amplifies), then units, then the largest relative coefficient
        struct Item { u32 level; float key; u32 k; u64 p; bool operator<(const Item& o) const { return level != o.level ? level > o.level : key != o.key ? key > o.key : k > o.k; } };
        std::vector<Item> heap;
        auto push = [&](u32 k, u32 level) {
            u32 g = xr[k];
            u64 p = find(g, k);
            double a = std::fabs(S.L.near[G.val[p]]);
            heap.push_back({a < 0.1 * top[g] ? level | 1u << 31 : level, a == 1 ? -2.f - float(a / top[g]) : -float(a / top[g]), k, p});
            std::push_heap(heap.begin(), heap.end());
        };
        for (u32 k = 0; k < n; k++) if (cnt[k] == 1) push(k, 0);
        while (!heap.empty()) {
            std::pop_heap(heap.begin(), heap.end());
            Item it = heap.back();
            heap.pop_back();
            if (cnt[it.k] != 1) continue;
            u32 g = xr[it.k];
            peel.push_back({g, u32(it.p - G.start[g])});
            left[g] = 0;
            for (u64 p = G.start[g]; p < G.start[g + 1]; p++) {
                u32 q = G.idx[p];
                if (!cand[q]) continue;
                cnt[q]--, xr[q] ^= g;
                if (cnt[q] == 1) push(q, (it.level & ~(1u << 31)) + 1);
            }
        }
        std::vector<Item>().swap(heap);
        st.peeled = peel.size();
        for (u32 g = 0; g < m; g++) if (left[g]) crow.push_back(g);
        st.core = crow.size();
        estimate_growth();
        st.growth = growth2;
        st.sec_peel = now() - t0;
        if (crow.empty()) return;
        t0 = now();
        if (crow.size() > lim.core_max) throw CoreLimit("core of " + std::to_string(crow.size()) + " rows is above the limit");
        cnum.assign(n, NOID);
        std::vector<std::vector<CoreLU::Ent>> R(crow.size());
        std::vector<uint8_t> hard(crow.size());
        std::vector<uint8_t> pick;
        if (!room.empty() && cap != UINT32_MAX) {
            u64 open = 0;
            for (u32 k = 0; k < n; k++) open += cand[k] && cnt[k];
            if (open > 3 * u64(crow.size())) {
                pick.assign(n, 0);
                std::vector<std::pair<float, u32>> best;
                for (u32 g : crow) {
                    best.clear();
                    for (u64 p = G.start[g]; p < G.start[g + 1]; p++) if (cand[G.idx[p]]) best.push_back({-room[G.idx[p]] * float(std::fabs(S.L.near[G.val[p]])), G.idx[p]});
                    if (best.size() > cap) std::nth_element(best.begin(), best.begin() + cap, best.end()), best.resize(cap), thinned = true;
                    for (auto& [w, k] : best) pick[k] = 1;
                }
            }
        }
        for (u32 i = 0; i < crow.size(); i++) {
            u32 g = crow[i];
            hard[i] = kind[g] == 1;
            for (u64 p = G.start[g]; p < G.start[g + 1]; p++) {
                u32 k = G.idx[p];
                if (!cand[k] || (thinned && !pick[k])) continue;
                if (cnum[k] == NOID) cnum[k] = u32(ccol.size()), ccol.push_back(k);
                R[i].push_back({cnum[k], S.L.near[G.val[p]], S.L.res[G.val[p]]});
            }
        }
        st.core_cols = ccol.size();
        lu.factor(R, u32(ccol.size()), hard, lim, lim.pivot);
        st.pivots = lu.size(), st.dependent = lu.dependent.size(), st.fill = lu.fill;
        // connected blocks
        std::vector<u32> uf(lu.size());
        std::iota(uf.begin(), uf.end(), 0);
        auto root = [&](u32 a) { while (uf[a] != a) a = uf[a] = uf[uf[a]]; return a; };
        for (u32 s = 0; s < lu.size(); s++) {
            for (u64 p = lu.ls[s]; p < lu.ls[s + 1]; p++) uf[root(lu.L[p].t)] = root(s);
            for (u64 p = lu.us[s]; p < lu.us[s + 1]; p++) uf[root(lu.U[p].t)] = root(s);
        }
        std::vector<u32> num(lu.size(), NOID);
        at.resize(lu.size());
        for (u32 s = 0; s < lu.size(); s++) {
            u32 r = root(s);
            if (num[r] == NOID) num[r] = u32(comp.size()), comp.emplace_back();
            at[s] = u32(comp[num[r]].size());
            comp[num[r]].push_back(s);
        }
        st.blocks = comp.size();
        for (auto& c : comp) st.largest = std::max<u64>(st.largest, c.size());
        st.sec_lu = now() - t0;
    }
    /// moves pivots of z so that every imposed row holds exactly. Soft rows that contradict others go to `drop`.
    bool solve(Point& z, std::vector<u32>& drop, std::vector<Inconsistent>& bad) {
        double t0 = now();
        deadline = t0 + lim.seconds;
        st.move = 0, st.moved = 0;
        drop.clear(), bad.clear();
        if (growth2 > 24) {
            std::vector<double> top(std::max(1, lim.threads), 0);
            parallel_for(peel.size(), lim.threads, 1 << 10, [&](size_t a, size_t b, int t) { for (size_t q = a; q < b; q++) top[t] = std::max(top[t], std::fabs(nearest(residual(peel[q].first, z)))); });
            double r = *std::max_element(top.begin(), top.end());
            if (r > 0 && std::log2(r) + growth2 > -40) refine(z);
        }
        std::vector<std::vector<std::pair<u32, mpq_class>>> sol(comp.size());
        std::vector<u64> used(comp.size(), 0);
        std::atomic<bool> fail{false};
        std::atomic<u64> total{0};
        parallel_for(comp.size(), lim.threads, 1, [&](size_t lo, size_t hi, int) {
            for (size_t b = lo; b < hi && !fail; b++) {
                auto& list = comp[b];
                std::vector<mpq_class> r(list.size()), sc, x;
                bool any = false;
                for (size_t q = 0; q < list.size(); q++) r[q] = residual(crow[lu.piv[list[q]].first], z), any |= sgn(r[q]) != 0;
                if (!any) continue;
                if (list.size() == 1) {
                    u32 g = crow[lu.piv[list[0]].first], k = ccol[lu.piv[list[0]].second];
                    u64 p = std::lower_bound(S.G.idx.begin() + S.G.start[g], S.G.idx.begin() + S.G.start[g + 1], k) - S.G.idx.begin();
                    sol[b].push_back({k, r[0] / S.L.value[S.G.val[p]]});
                    continue;
                }
                IntRows N = integer_rows(S, lu, crow, cnum, list, at, sc);
                mpz_class R = 1;
                for (size_t q = 0; q < list.size(); q++) r[q] *= sc[q], mpz_lcm(R.get_mpz_t(), R.get_mpz_t(), r[q].get_den_mpz_t());
                std::vector<mpz_class> rho(list.size());
                std::vector<u64> is(list.size());
                for (size_t q = 0; q < list.size(); q++) rho[q] = r[q].get_num() * (R / r[q].get_den()), is[q] = inv61(res61(sc[q]));
                bool ok = lift_padic(N, std::move(rho), R, [&](std::vector<u64>& v) {
                    for (size_t q = 0; q < v.size(); q++) v[q] = mul61(v[q], is[q]);
                    lu.solve(list, at, v);
                }, lim.bits_max, x, used[b], deadline);
                if (!ok) { fail = true; break; }
                for (size_t q = 0; q < list.size(); q++)
                    if (sgn(x[q])) total += bits(x[q].get_num()) + bits(x[q].get_den()), sol[b].push_back({ccol[lu.piv[list[q]].second], std::move(x[q])});
            }
        });
        for (u64 d : used) st.digits = std::max(st.digits, d);
        if (fail) throw CoreLimit("p-adic lifting: a pivot value needs more than " + std::to_string(lim.bits_max) + " bits, or the time limit");
        if (total > lim.total_bits_max) throw CoreLimit("pivot values need " + std::to_string(total.load()) + " bits");
        for (auto& s : sol)
            for (auto& [k, d] : s) st.move = std::max(st.move, std::fabs(d.get_d())), st.moved++, z.set(k, z.get(k) + d);
        sol.clear();
        for (u32 i : lu.dependent) {
            u32 g = crow[i];
            mpq_class r = residual(g, z);
            if (sgn(r) == 0) continue;
            if (kind[g] != 1) drop.push_back(g);  // the caller may have released a soft row since the factorisation
            else bad.push_back({g, r, {}});
        }
        if (!bad.empty()) { st.sec_solve += now() - t0; return false; }
        u64 tot = total;
        for (size_t q = peel.size(); q-- > 0;) {
            auto [g, off] = peel[q];
            mpq_class r = residual(g, z);
            if (sgn(r) == 0) continue;
            u64 p = S.G.start[g] + off;
            r /= S.L.value[S.G.val[p]];
            u32 k = S.G.idx[p];
            st.move = std::max(st.move, std::fabs(r.get_d())), st.moved++;
            r += z.get(k);
            u64 w = bits(r.get_num()) + bits(r.get_den());
            tot += w > 200 ? w : 0;
            if (w > lim.bits_max || tot > lim.total_bits_max) throw CoreLimit("peel: a pivot value needs " + std::to_string(w) + " bits, all together " + std::to_string(tot));
            z.set(k, r);
            if (!(q & 1023) && now() > deadline) throw CoreLimit("peel: time limit with " + std::to_string(q) + " rows left");
        }
        st.sec_solve += now() - t0;
        return true;
    }
    /// multipliers of a dependent row: row = sum lambda_g G_g on every candidate entry
    void multipliers(Inconsistent& b) {
        b.lambda.clear();
        std::vector<std::vector<mpq_class>> a(comp.size());
        std::vector<u32> cof(lu.size());
        for (u32 c = 0; c < comp.size(); c++) for (u32 s : comp[c]) cof[s] = c;
        for (u64 p = S.G.start[b.row]; p < S.G.start[b.row + 1]; p++) {
            u32 c = cnum[S.G.idx[p]];
            if (c == NOID || lu.cstep[c] == NOID) continue;
            u32 s = lu.cstep[c];
            auto& v = a[cof[s]];
            if (v.empty()) v.resize(comp[cof[s]].size());
            v[at[s]] = S.L.value[S.G.val[p]];
        }
        for (u32 c = 0; c < comp.size(); c++) {
            if (a[c].empty()) continue;
            auto& list = comp[c];
            std::vector<mpq_class> sc, x;
            IntRows N = flip(integer_rows(S, lu, crow, cnum, list, at, sc));
            mpz_class R = 1;
            for (auto& v : a[c]) mpz_lcm(R.get_mpz_t(), R.get_mpz_t(), v.get_den_mpz_t());
            std::vector<mpz_class> rho(list.size());
            for (size_t q = 0; q < list.size(); q++) rho[q] = a[c][q].get_num() * (R / a[c][q].get_den());
            std::vector<u64> is(list.size());
            for (size_t q = 0; q < list.size(); q++) is[q] = inv61(res61(sc[q]));
            u64 dig;
            bool ok = lift_padic(N, std::move(rho), R, [&](std::vector<u64>& v) {
                lu.solve_transposed(list, at, v);
                for (size_t q = 0; q < v.size(); q++) v[q] = mul61(v[q], is[q]);
            }, lim.bits_max, x, dig, deadline);
            if (!ok) throw CoreLimit("p-adic lifting of row multipliers: bit or time limit");
            for (size_t q = 0; q < list.size(); q++) if (sgn(x[q])) b.lambda.push_back({crow[lu.piv[list[q]].first], x[q] * sc[q]});
        }
    }
};
}  // namespace excert
