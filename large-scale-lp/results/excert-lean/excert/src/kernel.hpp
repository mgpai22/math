// One lifting kernel for prices, plans, Farkas rays and unbounded rays: an exact rational point of
//   { glo <= G z <= ghi, zlo <= z <= zhi }
// near a floating-point point. DESIGN.md section 6.
#pragma once
#include "elim.hpp"

namespace excert {
struct Attempt {
    std::string how, fail;
    Snapper::Stats snap;
    u64 equalities = 0, promoted = 0, released = 0, rounds = 0, violated = 0, box = 0;
    double worst = 0, t = 0, seconds = 0;
};
struct Lift {
    enum Status { NONE, AS_IS, VERTEX, BLEND, INTERIOR, FARKAS } status = NONE;
    Point z;
    std::vector<std::pair<u32, mpq_class>> lambda;  // FARKAS: multipliers of hard rows that contradict the box
    std::vector<Attempt> log;
    bool ok() const { return status != NONE && status != FARKAS; }
    const char* name() const {
        static const char* s[] = {"none", "as_is", "vertex", "blend", "interior", "farkas"};
        return s[status];
    }
};

class Kernel {
    const System& S;
    const Limits& lim;
    const Literals& L;

    double lo(u32 k) const { return S.zlo[k] == NOID ? -DINF : L.near[S.zlo[k]]; }
    double hi(u32 k) const { return S.zhi[k] == NOID ? DINF : L.near[S.zhi[k]]; }
    bool open_box(u32 k) const { return S.zlo[k] == NOID || S.zhi[k] == NOID || S.zlo[k] != S.zhi[k]; }

    /// smallest slack of row g at z: exact sign, approximate size. side: -1 lower, +1 upper
    double slack(Acc& acc, u32 g, const Point& z, int* side = nullptr) const {
        Id a = S.glo[g], b = S.ghi[g];
        if (a == NOID && b == NOID) return DINF;
        Approx v = approx_dot(L, S.G, g, z);
        double sa = a == NOID ? DINF : v.v - L.near[a], sb = b == NOID ? DINF : L.near[b] - v.v;
        double ea = v.err + (a == NOID ? 0 : std::fabs(L.near[a]) * ULP) + (b == NOID ? 0 : std::fabs(L.near[b]) * ULP);
        if (side) *side = sa <= sb ? -1 : 1;
        double s = std::min(sa, sb);
        if (s > 4 * ea || s < -1e3 * ea) return s;
        acc.clear();
        exact_dot(acc, S.G, g, z);
        mpq_class q, x, y;
        acc.get(q);
        if (a != NOID) x = q - L.value[a];
        if (b != NOID) y = L.value[b] - q;
        bool low = b == NOID || (a != NOID && x <= y);
        if (side) *side = low ? -1 : 1;
        return nearest(low ? x : y);
    }
    struct Check { u64 rows = 0, box = 0; double worst = 0; bool ok() const { return !rows && !box; } };
    Check check(const Point& z, std::vector<std::pair<u32, int>>* rows = nullptr, std::vector<std::pair<u32, int>>* box = nullptr, bool stop = false) const {
        std::vector<Check> c(std::max(1, lim.threads));
        std::mutex mu;
        std::atomic<bool> bad{false};
        parallel_for(S.n(), lim.threads, 1 << 14, [&](size_t a, size_t b, int t) {
            for (size_t k = a; k < b && !(stop && bad); k++) {
                int s = S.zlo[k] != NOID && z.cmp_lit(k, S.zlo[k]) < 0 ? -1 : S.zhi[k] != NOID && z.cmp_lit(k, S.zhi[k]) > 0 ? 1 : 0;
                if (!s) continue;
                c[t].box++, bad = true;
                c[t].worst = std::max(c[t].worst, std::fabs(nearest(z.get(k) - L.value[s < 0 ? S.zlo[k] : S.zhi[k]])));
                if (box) { std::lock_guard<std::mutex> g(mu); box->push_back({u32(k), s}); }
            }
        });
        parallel_for(S.m(), lim.threads, 1 << 11, [&](size_t a, size_t b, int t) {
            Acc acc;
            for (size_t g = a; g < b && !(stop && bad); g++) {
                int side;
                double s = slack(acc, u32(g), z, &side);
                if (s >= 0) continue;
                c[t].rows++, c[t].worst = std::max(c[t].worst, -s), bad = true;
                if (rows) { std::lock_guard<std::mutex> l(mu); rows->push_back({u32(g), side}); }
            }
        });
        for (size_t t = 1; t < c.size(); t++) c[0].rows += c[t].rows, c[0].box += c[t].box, c[0].worst = std::max(c[0].worst, c[t].worst);
        if (rows) std::sort(rows->begin(), rows->end());
        if (box) std::sort(box->begin(), box->end());
        return c[0];
    }
    /// float point -> box. Entries within `near` of a bound sit on it.
    Point clip(const std::vector<double>& v, double near) const {
        Point z(L, S.n());
        for (u32 k = 0; k < S.n(); k++) {
            double a = lo(k), b = hi(k);
            if (v[k] <= a || v[k] - a <= near) z.set_lit(k, S.zlo[k]);
            else if (v[k] >= b || b - v[k] <= near) z.set_lit(k, S.zhi[k]);
            else z.set(k, v[k]);
        }
        return z;
    }
    /// nearest rational with a small denominator, if there is one within tol
    static bool simple(double v, double tol, long qmax, mpq_class& out) {
        double x = v, f;
        i64 p0 = 1, q0 = 0, p1 = i64(std::floor(x)), q1 = 1;
        if (std::fabs(v) > 1e12) return false;
        for (int it = 0; it < 40; it++) {
            if (std::fabs(double(p1) / double(q1) - v) <= tol) { out = mpq_class(mpz_class((long)p1), mpz_class((long)q1)); out.canonicalize(); return true; }
            f = x - std::floor(x);
            if (f < 1e-12) return false;
            x = 1 / f;
            i64 a = i64(std::floor(x)), p2, q2;
            if (a > qmax || (q2 = a * q1 + q0) > qmax) return false;
            p2 = a * p1 + p0;
            p0 = p1, q0 = q1, p1 = p2, q1 = q2;
        }
        return false;
    }
    /// snap with release of entries at a bound when hard rows contradict each other (DESIGN.md 6.4)
    enum Outcome { OK, INFEASIBLE, STUCK };
    Outcome settle(std::unique_ptr<Snapper>& sn, Point& z, const Point& start, std::vector<uint8_t>& kind, const std::vector<Id>& side, std::vector<uint8_t>& cand, Attempt& at, std::vector<u32>& dropped, Lift& out, u32& cap) {
        std::vector<float> room(S.n());
        for (u32 k = 0; k < S.n(); k++) room[k] = float(std::min(1e30, std::min(start.near(k) - lo(k), hi(k) - start.near(k))));
        for (int it = 0; it <= lim.releases; it++) {
            if (!sn) sn = std::make_unique<Snapper>(S, lim, kind, side, cand, room, cap);
            z = start;
            std::vector<Inconsistent> bad;
            bool good;
            {
                struct Keep { Attempt& a; Snapper& s; ~Keep() { a.snap = s.st; } } keep{at, *sn};  // also when the solve is given up
                good = sn->solve(z, dropped, bad);
            }
            if (sn->thinned && (!good || !dropped.empty())) { cap = cap > 1000 ? UINT32_MAX : cap * 4, it--; sn.reset(); continue; }
            trace("settle it %d: equalities %llu peeled %llu core %llu x %llu dependent %llu blocks %llu largest %llu digits %llu growth %.1f good %d bad %zu dropped %zu solve %.1fs", it, (unsigned long long)sn->st.rows, (unsigned long long)sn->st.peeled, (unsigned long long)sn->st.core, (unsigned long long)sn->st.core_cols, (unsigned long long)sn->st.dependent, (unsigned long long)sn->st.blocks, (unsigned long long)sn->st.largest, (unsigned long long)sn->st.digits, sn->st.growth, int(good), bad.size(), dropped.size(), sn->st.sec_solve);
            if (good) return OK;
            if (it == lim.releases) break;
            std::vector<u32> fresh;
            for (auto& b : bad) {
                if (bad.size() > 200 && &b - bad.data() >= 200) break;
                sn->multipliers(b);
                std::map<u32, mpq_class> al;  // row - sum lambda_g G_g
                for (u64 p = S.G.start[b.row]; p < S.G.start[b.row + 1]; p++) al[S.G.idx[p]] += L.value[S.G.val[p]];
                for (auto& [g, l] : b.lambda) for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) al[S.G.idx[p]] -= l * L.value[S.G.val[p]];
                u32 best = NOID;
                double size = 0;
                for (auto& [k, v] : al) {
                    int s = sgn(v) * sgn(b.r);
                    if (!s || cand[k] || !open_box(k)) continue;
                    // the entry must be able to move in the direction that reduces |r|
                    if (s > 0 ? S.zhi[k] != NOID && start.cmp_lit(k, S.zhi[k]) >= 0 : S.zlo[k] != NOID && start.cmp_lit(k, S.zlo[k]) <= 0) continue;
                    double w = std::fabs(v.get_d());
                    if (w > size) size = w, best = k;
                }
                if (best != NOID) { fresh.push_back(best); continue; }
                // every entry of the combination is at its extreme: lambda is a Farkas ray
                if (out.lambda.empty()) {
                    out.lambda = b.lambda;
                    for (auto& [g, l] : out.lambda) l = -l;
                    out.lambda.push_back({b.row, mpq_class(1)});
                    if (sgn(b.r) < 0) for (auto& [g, l] : out.lambda) l = -l;
                }
            }
            if (!out.lambda.empty()) return INFEASIBLE;
            if (fresh.empty()) return STUCK;
            for (u32 k : fresh) if (!cand[k]) cand[k] = 1, at.released++;
            sn.reset();
        }
        return STUCK;
    }
    template <class F> static void attempt(Lift& out, const std::string& how, F f) {
        Attempt a;
        a.how = how;
        double t0 = now();
        try { f(a); } catch (CoreLimit& e) { a.fail = e.what(); }
        a.seconds = now() - t0;
        out.log.push_back(a);
    }
public:
    Kernel(const System& s, const Limits& l) : S(s), lim(l), L(s.L) {}

    /// 1. the clipped point, the same with entries on near bounds, the same with entries on near simple fractions
    void as_is(const std::vector<double>& zhat, Lift& out) const {
        attempt(out, "as_is", [&](Attempt& a) {
            for (int v = 0; v < 4; v++) {
                Point z = clip(zhat, v ? lim.near : 0);
                if (v >= 2) {
                    mpq_class q;
                    for (u32 k = 0; k < S.n(); k++)
                        if (z.near(k) != 0 && z.is_lit(k, NOID) && simple(z.near(k), lim.near * (v == 2 ? 1 : 1e-1) * std::max(1.0, std::fabs(z.near(k))), v == 2 ? 1 : 10000, q)) z.set(k, q);
                }
                Check c = check(z, nullptr, nullptr, v > 0);
                if (!v) a.violated = c.rows, a.box = c.box, a.worst = c.worst;
                if (c.ok()) { static const char* s[] = {"as_is", "as_is:bounds", "as_is:integers", "as_is:fractions"}; a.how = s[v]; out.status = Lift::AS_IS, out.z = std::move(z); return; }
            }
            a.fail = "violated";
        });
    }

    /// 2. the vertex that the point stands for. Tight rows become equalities, entries off their bounds are the pivots.
    /// Rows and entries that end on the wrong side by rounding are pinned to that side, and the solve is repeated.
    /// con, var: optional basis status (0 lower, 1 basic, 2 upper, 3 zero, 4 nonbasic) of rows and entries.
    /// pin: value that a row without sides takes if it is tight.
    void vertex(const std::vector<double>& zhat, const int8_t* con, const int8_t* var, const std::vector<Id>* pin, double tight, int rounds, Lift& out) {
        attempt(out, std::string("vertex:") + (con ? "basis" : "tight"), [&](Attempt& a) {
            Point start = clip(zhat, con ? 0 : std::max(lim.near, tight));
            std::vector<uint8_t> kind(S.m(), 0), cand(S.n(), 0);
            std::vector<Id> side(S.m(), NOID);
            if (var)
                for (u32 k = 0; k < S.n(); k++) {
                    if (var[k] == 1) { cand[k] = 1; continue; }
                    bool low = var[k] == 0 || (var[k] != 2 && (S.zhi[k] == NOID || std::fabs(zhat[k] - lo(k)) <= std::fabs(hi(k) - zhat[k])));
                    if (low && S.zlo[k] != NOID) start.set_lit(k, S.zlo[k]);
                    else if (!low && S.zhi[k] != NOID) start.set_lit(k, S.zhi[k]);
                    else if (S.zlo[k] != NOID) start.set_lit(k, S.zlo[k]);
                    else if (S.zhi[k] != NOID) start.set_lit(k, S.zhi[k]);
                    else start.set_lit(k, 0);
                }
            else
                for (u32 k = 0; k < S.n(); k++) cand[k] = open_box(k) && !(S.zlo[k] != NOID && start.is_lit(k, S.zlo[k])) && !(S.zhi[k] != NOID && start.is_lit(k, S.zhi[k]));
            parallel_for(S.m(), lim.threads, 1 << 11, [&](size_t x, size_t y, int) {
                Acc acc;
                for (size_t g = x; g < y; g++) {
                    if (S.glo[g] == NOID && S.ghi[g] == NOID) {
                        if (!pin || (con && con[g] == 1)) continue;
                        if (!con) {
                            Approx v = approx_dot(L, S.G, u32(g), start);
                            if (std::fabs(v.v - L.near[(*pin)[g]]) > tight * std::max(1.0, std::fabs(L.near[(*pin)[g]]))) continue;
                        }
                        kind[g] = 2, side[g] = (*pin)[g];
                        continue;
                    }
                    if (S.glo[g] == S.ghi[g]) { kind[g] = 1, side[g] = S.glo[g]; continue; }
                    int s = 0;
                    if (con) { if (con[g] == 1) continue; s = con[g] == 0 ? -1 : con[g] == 2 ? 1 : 0; }
                    int near_side = -1;
                    double w = slack(acc, u32(g), start, &near_side);
                    if (!con && std::fabs(w) > tight * std::max(1.0, std::fabs(L.near[near_side < 0 ? S.glo[g] : S.ghi[g]]))) continue;
                    if (!s || (s < 0 ? S.glo[g] : S.ghi[g]) == NOID) s = near_side;
                    kind[g] = 2, side[g] = s < 0 ? S.glo[g] : S.ghi[g];
                }
            });
            std::unique_ptr<Snapper> sn;
            Point z;
            std::vector<u32> dropped;
            std::vector<uint8_t> never(S.m(), 0);
            u32 cap = 4;
            for (int r = 0; r < rounds; r++) {
                a.rounds = r + 1;
                Outcome o = settle(sn, z, start, kind, side, cand, a, dropped, out, cap);
                if (o == INFEASIBLE) { out.status = Lift::FARKAS; return; }
                if (o == STUCK) { a.fail = "equalities do not fit"; return; }
                std::vector<std::pair<u32, int>> rows, box;
                Check c = check(z, &rows, &box);
                if (!r) a.violated = c.rows, a.box = c.box, a.worst = c.worst;
                a.equalities = sn->st.rows;
                if (c.ok()) { out.status = Lift::VERTEX, out.z = std::move(z); return; }
                if (c.worst > 1e-4) { a.fail = "vertex is not feasible: " + std::to_string(c.rows) + " rows, " + std::to_string(c.box) + " bounds, worst " + std::to_string(c.worst); return; }
                bool any = false;
                for (u32 g : dropped) kind[g] = 0;
                for (auto& [g, s] : rows) {
                    if (kind[g] || never[g]) continue;
                    if (S.glo[g] != S.ghi[g]) kind[g] = 2, side[g] = s < 0 ? S.glo[g] : S.ghi[g], a.promoted++, any = true, never[g] = r > 3;
                }
                for (auto& [k, s] : box) if (cand[k]) cand[k] = 0, start.set_lit(k, s < 0 ? S.zlo[k] : S.zhi[k]), any = true, a.promoted++;
                if (!any) { a.fail = "vertex repair makes no progress: " + std::to_string(c.rows) + " rows, " + std::to_string(c.box) + " bounds"; return; }
                sn.reset();
            }
            a.fail = "vertex repair: round limit";
        });
    }

    /// 3. blend with a second point that has slack wherever slack is possible (DESIGN.md 6.2). width: intended slack per row.
    void blend(const std::vector<double>& zhat, const std::vector<double>& zint, const std::vector<double>& width, Lift& out) {
        attempt(out, "blend", [&](Attempt& a) {
            const u32 m = S.m(), n = S.n();
            std::vector<uint8_t> kind(m, 0), cand(n, 0), keep(m, 0);
            std::vector<Id> side(m, NOID);
            for (u32 g = 0; g < m; g++) if (S.glo[g] != NOID && S.glo[g] == S.ghi[g]) kind[g] = 1, side[g] = S.glo[g];
            const Point refp = clip(zint, 0);
            const Point start = clip(zint, lim.near);
            for (u32 k = 0; k < n; k++) cand[k] = (S.zlo[k] == NOID || refp.near(k) - lo(k) > lim.near) && (S.zhi[k] == NOID || hi(k) - refp.near(k) > lim.near);
            std::unique_ptr<Snapper> sn;
            Point zi, zh;
            std::vector<u32> dropped;
            std::vector<std::pair<u32, int>> last;
            u32 cap = 4;
            for (int r = 0;; r++) {
                a.rounds = r + 1;
                Outcome o = settle(sn, zi, start, kind, side, cand, a, dropped, out, cap);
                if (o == INFEASIBLE) { out.status = Lift::FARKAS; return; }
                if (o == STUCK) { a.fail = "equalities do not fit"; return; }
                for (u32 g : dropped) kind[g] = 0, keep[g] = 1;
                last.clear();
                std::mutex mu;
                parallel_for(m, lim.threads, 1 << 11, [&](size_t x, size_t y, int) {
                    Acc acc;
                    for (size_t g = x; g < y; g++) {
                        if (kind[g] || keep[g] || (S.glo[g] == NOID && S.ghi[g] == NOID)) continue;
                        int s = -1;
                        if (slack(acc, u32(g), zi, &s) > width[g] / 1000) continue;
                        std::lock_guard<std::mutex> l(mu);
                        last.push_back({u32(g), s});
                    }
                });
                trace("round %d: promote %zu", r, last.size());
                if (last.empty() || r == lim.blend_rounds) break;  // a batch that was never imposed stays out
                for (auto& [g, s] : last) kind[g] = 2, side[g] = s < 0 ? (S.pin_lo ? *S.pin_lo : S.glo)[g] : (S.pin_hi ? *S.pin_hi : S.ghi)[g];
                a.promoted += last.size();
                sn.reset();
            }
            a.equalities = sn->st.rows;
            std::vector<Inconsistent> bad;
            Point hat = clip(zhat, lim.near);
            zh = hat;
            trace("solve at the point");
            if (!sn->solve(zh, dropped, bad)) {
                trace("%zu hard rows fix entries that are not pivots", bad.size());
                // a combination of hard rows fixes entries that are not pivots: take those from the interior point
                for (auto& b : bad) {
                    sn->multipliers(b);
                    std::map<u32, mpq_class> al;
                    for (u64 p = S.G.start[b.row]; p < S.G.start[b.row + 1]; p++) al[S.G.idx[p]] += L.value[S.G.val[p]];
                    for (auto& [g, l] : b.lambda) for (u64 p = S.G.start[g]; p < S.G.start[g + 1]; p++) al[S.G.idx[p]] -= l * L.value[S.G.val[p]];
                    for (auto& [k, v] : al) if (sgn(v) && !cand[k]) copy(hat, start, k);
                }
                zh = hat;
                if (!sn->solve(zh, dropped, bad)) zh = zi;
            }
            for (u32 g : dropped) kind[g] = 0;
            // least and greatest weight that every constraint allows
            struct W { double lo = 0, hi = 1; u64 cnt = 0, neg = 0; double worst = 0; };
            std::vector<W> w(std::max(1, lim.threads));
            auto need = [](W& q, double h, double i) {
                if (h < 0) q.cnt++, q.worst = std::max(q.worst, -h);
                if (i < 0) q.neg++;
                if (h < 0 && i <= 0) q.lo = 2;
                else if (h < 0) q.lo = std::max(q.lo, -h / (i - h) * (1 + 1e-9));
                else if (i < 0) q.hi = std::min(q.hi, h / (h - i) * (1 - 1e-9));
            };
            parallel_for(m, lim.threads, 1 << 11, [&](size_t x, size_t y, int t) {
                Acc acc;
                mpq_class va, vb;
                for (size_t g = x; g < y; g++) {
                    if (kind[g] || (S.glo[g] == NOID && S.ghi[g] == NOID)) continue;
                    double h = slack(acc, u32(g), zh), i = slack(acc, u32(g), zi);
                    if (h >= 0 && i >= 0) continue;
                    acc.clear(), exact_dot(acc, S.G, u32(g), zh), acc.get(va);
                    acc.clear(), exact_dot(acc, S.G, u32(g), zi), acc.get(vb);
                    if (S.glo[g] != NOID) need(w[t], nearest(va - L.value[S.glo[g]]), nearest(vb - L.value[S.glo[g]]));
                    if (S.ghi[g] != NOID) need(w[t], nearest(L.value[S.ghi[g]] - va), nearest(L.value[S.ghi[g]] - vb));
                }
            });
            for (u32 k = 0; k < n; k++) {
                bool c = (S.zlo[k] != NOID && (zh.cmp_lit(k, S.zlo[k]) < 0 || zi.cmp_lit(k, S.zlo[k]) < 0)) || (S.zhi[k] != NOID && (zh.cmp_lit(k, S.zhi[k]) > 0 || zi.cmp_lit(k, S.zhi[k]) > 0));
                if (!c) continue;
                mpq_class h = zh.get(k), i = zi.get(k);
                if (S.zlo[k] != NOID) need(w[0], nearest(h - L.value[S.zlo[k]]), nearest(i - L.value[S.zlo[k]]));
                if (S.zhi[k] != NOID) need(w[0], nearest(L.value[S.zhi[k]] - h), nearest(L.value[S.zhi[k]] - i));
            }
            for (size_t t = 1; t < w.size(); t++) w[0].lo = std::max(w[0].lo, w[t].lo), w[0].hi = std::min(w[0].hi, w[t].hi), w[0].cnt += w[t].cnt, w[0].neg += w[t].neg, w[0].worst = std::max(w[0].worst, w[t].worst);
            a.violated = w[0].cnt, a.box = w[0].neg, a.worst = w[0].worst;
            trace("weights: needed %g allowed %g, violated at the point %llu worst %g, at the interior point %llu", w[0].lo, w[0].hi, (unsigned long long)w[0].cnt, w[0].worst, (unsigned long long)w[0].neg);
            if (w[0].lo > w[0].hi) { a.fail = "no blend: " + std::to_string(w[0].neg) + " constraints fail at the interior point, weight " + std::to_string(w[0].lo) + " needed, " + std::to_string(w[0].hi) + " allowed"; return; }
            // compact form: two doubles per entry, pivots exact
            double t = w[0].lo;
            for (int it = 0; it < 40; it++) {
                trace("compact form with weight %g", t);
                Point z(L, n);
                parallel_for(n, 1, n, [&](size_t x, size_t y, int) {
                    for (size_t k = x; k < y; k++) {
                        if (t == 0 || zh.same(k, zi)) { copy(z, zh, k); continue; }
                        if (t >= 1) { copy(z, zi, k); continue; }
                        double d = (zi.near(k) - zh.near(k)) + (zi.tail(k) - zh.tail(k)), s = t * d, v = zh.near(k) + s;  // two-sum
                        double bb = v - zh.near(k), e = (zh.near(k) - (v - bb)) + (s - bb) + zh.tail(k);
                        double v2 = v + e;
                        z.set(k, v2, e - (v2 - v));
                        if (S.zlo[k] != NOID && z.cmp_lit(k, S.zlo[k]) < 0) z.set_lit(k, S.zlo[k]);
                        if (S.zhi[k] != NOID && z.cmp_lit(k, S.zhi[k]) > 0) z.set_lit(k, S.zhi[k]);
                    }
                });
                bool fits = sn->solve(z, dropped, bad);
                if (fits && check(z, nullptr, nullptr, true).ok()) {
                    a.t = t;
                    out.status = t >= 1 ? Lift::INTERIOR : Lift::BLEND, out.z = std::move(z);
                    return;
                }
                if (t >= 1) break;
                t = std::min(1.0, std::max(4 * t, std::ldexp(1.0, -60)));
                if (t > w[0].hi) { if (w[0].hi < 1) break; t = 1; }
            }
            // exact blend
            mpq_class te(std::min(1.0, w[0].lo * (1 + 1e-6)));
            Point z = zh;
            for (u32 k = 0; k < n; k++) if (!zh.same(k, zi)) z.set(k, (1 - te) * zh.get(k) + te * zi.get(k));
            if (check(z, nullptr, nullptr, true).ok()) { a.t = te.get_d(), a.how = "blend:exact", out.status = Lift::BLEND, out.z = std::move(z); return; }
            a.fail = "no weight passes the exact test";
        });
    }
private:
    static void copy(Point& to, const Point& from, size_t k) { to.assign(k, from); }
};
}  // namespace excert
