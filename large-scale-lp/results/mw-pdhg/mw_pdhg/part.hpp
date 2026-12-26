// Automatic block partition of an LP from its sparsity pattern alone (DESIGN.md section 3).
// Hubs out -> alternating ascent of Barber's bipartite modularity -> Louvain on the quotient -> hubs back -> Louvain ->
// merge until every block has conductance <= phi. Every nonzero has weight 1. Deterministic for any thread count.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <map>
#include <numeric>
#include <omp.h>
#include <vector>

namespace part {
using std::vector;
typedef std::pair<int, double> Edge;

struct Pattern { int m, n; const int *Ap, *Ai, *Tp, *Ti; }; // by rows and by columns
struct Result { int K = 1; vector<int> row, col; double modularity = 0, cut = 0; int64_t hubs = 0; }; // labels 0..K-1, K = coupling block (only hubs)

struct Quotient { int n = 0; vector<int64_t> p; vector<int> i; vector<double> w, R, D; }; // off-diagonal weights; row and column volume of each node

inline void accumulate(vector<Edge> &v) {
    std::sort(v.begin(), v.end(), [](const Edge &a, const Edge &b) { return a.first < b.first; }); size_t k = 0;
    for (size_t s = 0; s < v.size(); s++) if (k && v[k - 1].first == v[s].first) v[k - 1].second += v[s].second; else v[k++] = v[s];
    v.resize(k);
}
inline int compact(vector<int> &a) { // renumber labels >= 0 in order of appearance
    int mx = -1; for (int x : a) mx = std::max(mx, x);
    vector<int> id(mx + 1, -1); int k = 0; for (int &x : a) if (x >= 0) { if (id[x] < 0) id[x] = k++; x = id[x]; }
    return k;
}
inline void assemble(Quotient &g, const vector<vector<Edge>> &nb) {
    g.p.assign(g.n + 1, 0); for (int k = 0; k < g.n; k++) g.p[k + 1] = g.p[k] + (int64_t) nb[k].size();
    g.i.resize(g.p[g.n]); g.w.resize(g.p[g.n]);
    for (int k = 0; k < g.n; k++) for (size_t s = 0; s < nb[k].size(); s++) { g.i[g.p[k] + s] = nb[k][s].first; g.w[g.p[k] + s] = nb[k][s].second; }
}
inline Quotient coarsen(const Quotient &q, const vector<int> &c, int K) {
    Quotient r; r.n = K; r.R.assign(K, 0); r.D.assign(K, 0); vector<vector<int>> mem(K); vector<vector<Edge>> nb(K);
    for (int v = 0; v < q.n; v++) { r.R[c[v]] += q.R[v]; r.D[c[v]] += q.D[v]; mem[c[v]].push_back(v); }
#pragma omp parallel for schedule(dynamic, 256)
    for (int k = 0; k < K; k++) { for (int v : mem[k]) for (int64_t t = q.p[v]; t < q.p[v + 1]; t++) if (c[q.i[t]] != k) nb[k].push_back({c[q.i[t]], q.w[t]}); accumulate(nb[k]); }
    assemble(r, nb); return r;
}
inline bool louvain(const Quotient &q, vector<int> &c, double W, double &gain) { // one level of serial moves
    vector<double> R(q.R), D(q.D), a(q.n, 0); vector<int> hit; c.resize(q.n); std::iota(c.begin(), c.end(), 0); bool any = false; gain = 0;
    for (int pass = 0; pass < 20; pass++) { double g = 0;
        for (int v = 0; v < q.n; v++) { int o = c[v]; hit.clear();
            for (int64_t t = q.p[v]; t < q.p[v + 1]; t++) { int k = c[q.i[t]]; if (a[k] == 0) hit.push_back(k); a[k] += q.w[t]; }
            R[o] -= q.R[v]; D[o] -= q.D[v]; auto f = [&](int k) { return a[k] - (q.R[v] * D[k] + q.D[v] * R[k]) / W; };
            int b = o; double fo = f(o), fb = fo; for (int k : hit) { double z = f(k); if (z > fb + 1e-12 || (z > fb - 1e-12 && b != o && k < b)) { fb = z; b = k; } }
            if (b != o && fb > fo + 1e-10) { c[v] = b; any = true; g += fb - fo; } else b = o;
            R[b] += q.R[v]; D[b] += q.D[v]; for (int k : hit) a[k] = 0; }
        gain += g; if (g < 1e-6 * W) break; }
    return any;
}

inline Result run(const Pattern &A, double phi, int kmax = 256) {
    const int m = A.m, n = A.n; const int64_t nz = A.Ap[m]; Result res; res.row.assign(m, 0); res.col.assign(n, 0); if (!nz) return res;
    auto degr = [&](int i) { return A.Ap[i + 1] - A.Ap[i]; }; auto degc = [&](int j) { return A.Tp[j + 1] - A.Tp[j]; };
    // hubs touch too many others to belong to one block; a side made of hubs (set covering, transport) is not peeled
    int hub = (int) std::max(100., .5 * std::sqrt((double) nz)); vector<char> hr(m), hc(n); int64_t hz = 0;
    for (int i = 0; i < m; i++) if ((hr[i] = degr(i) > hub)) res.hubs++, hz += degr(i);
    for (int j = 0; j < n; j++) if ((hc[j] = degc(j) > hub)) res.hubs++, hz += degc(j);
    if (hz > .3 * nz) { std::fill(hr.begin(), hr.end(), 0); std::fill(hc.begin(), hc.end(), 0); res.hubs = 0; }
    vector<double> kr(m, 0), kc(n, 0), vol; double W = 0;
#pragma omp parallel for reduction(+ : W) schedule(static)
    for (int i = 0; i < m; i++) if (!hr[i]) { for (int t = A.Ap[i]; t < A.Ap[i + 1]; t++) kr[i] += !hc[A.Ai[t]]; W += kr[i]; }
#pragma omp parallel for schedule(static)
    for (int j = 0; j < n; j++) if (!hc[j]) for (int t = A.Tp[j]; t < A.Tp[j + 1]; t++) kc[j] += !hr[A.Ti[t]];
    if (W == 0) return res;
    // level 0: each half step is an exact ascent with the other side fixed
    vector<int> lr(m, -1), lc(n); std::iota(lc.begin(), lc.end(), 0); vol.resize(n);
    auto half = [&](int k, const int *p, const int *ix, const vector<char> &hs, const vector<char> &ho, const vector<double> &ks, const vector<double> &ko, const vector<int> &lo, vector<int> &ls) {
        std::fill(vol.begin(), vol.end(), 0.); for (size_t s = 0; s < lo.size(); s++) if (!ho[s] && lo[s] >= 0) vol[lo[s]] += ko[s];
        int64_t moved = 0;
#pragma omp parallel reduction(+ : moved)
        { vector<Edge> z;
#pragma omp for schedule(dynamic, 4096)
            for (int s = 0; s < k; s++) { if (hs[s]) continue; z.clear(); for (int t = p[s]; t < p[s + 1]; t++) if (!ho[ix[t]] && lo[ix[t]] >= 0) z.push_back({lo[ix[t]], 1.}); if (z.empty()) continue; accumulate(z);
                int b = ls[s]; double fb = -1e300; for (auto &e : z) { double f = e.second - ks[s] * vol[e.first] / W; if (f > fb + 1e-9 * ks[s] || (e.first == ls[s] && f >= fb - 1e-9 * ks[s])) { fb = f; b = e.first; } }
                if (b != ls[s]) { ls[s] = b; moved++; } } }
        return moved; };
    for (int it = 0; it < 8; it++) { int64_t a = half(m, A.Ap, A.Ai, hr, hc, kr, kc, lc, lr), b = half(n, A.Tp, A.Ti, hc, hr, kc, kr, lr, lc); if (a + b < 1e-3 * (m + (double) n)) break; }
    vector<int> lab(m + (size_t) n); int *lx = lab.data(), *ly = lx + m; // nodes that touch only hubs stay at -1 while the hubs are out
    for (int i = 0; i < m; i++) lx[i] = hr[i] ? -1 : lr[i];
    for (int j = 0; j < n; j++) ly[j] = !hc[j] && kc[j] > 0 ? lc[j] : -1;
    auto quotient = [&](int K, bool hubs) {
        Quotient g; g.n = K; g.R.assign(K, 0); g.D.assign(K, 0); vector<int64_t> p(K + 1, 0); for (int x : lab) if (x >= 0) p[x + 1]++;
        std::partial_sum(p.begin(), p.end(), p.begin()); vector<int64_t> mem(p[K]), w(p.begin(), p.end() - 1); for (size_t s = 0; s < lab.size(); s++) if (lab[s] >= 0) mem[w[lab[s]]++] = (int64_t) s;
        vector<vector<Edge>> nb(K);
#pragma omp parallel for schedule(dynamic, 512)
        for (int k = 0; k < K; k++) { auto &z = nb[k]; size_t lim = 1 << 12;
            for (int64_t s = p[k]; s < p[k + 1]; s++) { bool r = mem[s] < m; int v = (int) (r ? mem[s] : mem[s] - m); const int *q = r ? A.Ap : A.Tp, *ix = r ? A.Ai : A.Ti, *ol = r ? ly : lx; auto &ho = r ? hc : hr;
                for (int t = q[v]; t < q[v + 1]; t++) { if (!hubs && ho[ix[t]]) continue; (r ? g.R : g.D)[k] += 1; int o = ol[ix[t]]; if (o >= 0 && o != k) z.push_back({o, 1.}); }
                if (z.size() > lim) { accumulate(z); lim = std::max(lim, 2 * z.size()); } }
            accumulate(z); }
        assemble(g, nb); return g; };
    auto climb = [&](Quotient &g) { vector<int> cur(g.n), c; std::iota(cur.begin(), cur.end(), 0); double gn;
        for (int lev = 1; lev < 20 && louvain(g, c, W, gn); lev++) { int k = compact(c); for (int &x : cur) x = c[x]; g = coarsen(g, c, k); if (gn < 1e-5 * W) break; }
        for (int &x : lab) if (x >= 0) x = cur[x]; };
    int K = compact(lab); Quotient g = quotient(K, false); climb(g);
    K = g.n; for (int &x : lab) if (x < 0) x = K++;
    W = (double) nz; g = quotient(K, true); climb(g); K = g.n;
    { double in = W, e = 0; for (int k = 0; k < K; k++) { double c = 0; for (int64_t t = g.p[k]; t < g.p[k + 1]; t++) c += g.w[t]; in -= c / 2; e += g.R[k] * g.D[k] / W / W; } res.modularity = in / W - e; }
    // merge dust first, then the block with the worst cut/volume, until all blocks pass
    vector<double> v(K), cut(K, 0); vector<std::map<int, double>> nb(K); vector<char> alive(K, 1); vector<int> par(K), order(K); std::iota(par.begin(), par.end(), 0); order = par; int live = K, dust = -1;
    for (int k = 0; k < K; k++) { v[k] = g.R[k] + g.D[k]; for (int64_t t = g.p[k]; t < g.p[k + 1]; t++) { cut[k] += g.w[t]; nb[k][g.i[t]] = g.w[t]; } }
    auto merge = [&](int a, int b) { double w = 0; auto it = nb[a].find(b); if (it != nb[a].end()) w = it->second;
        nb[b].erase(a); for (auto &e : nb[a]) if (e.first != b) { nb[b][e.first] += e.second; auto &o = nb[e.first]; o.erase(a); o[b] += e.second; }
        nb[a].clear(); cut[b] += cut[a] - 2 * w; v[b] += v[a]; alive[a] = 0; par[a] = b; live--; };
    auto strongest = [&](int a) { int b = -1; double w = 0; for (auto &e : nb[a]) { double z = e.second / std::sqrt(v[e.first]); if (z > w) { w = z; b = e.first; } } return b; };
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return v[a] < v[b]; });
    for (int k : order) if (v[k] < W / 256) { int b = strongest(k); if (b < 0) { if (dust < 0) { dust = k; continue; } if (k == dust) continue; b = dust; } merge(k, b); }
    while (live > 1) { int a = -1; double f = -1; for (int k = 0; k < K; k++) if (alive[k] && cut[k] / v[k] > f) { f = cut[k] / v[k]; a = k; }
        if (f <= phi && live <= kmax) break;
        int b = strongest(a); // no neighbour left: join the two smallest blocks
        if (b < 0) { a = -1; for (int k = 0; k < K; k++) if (alive[k] && (a < 0 || v[k] < v[a])) a = k; for (int k = 0; k < K; k++) if (alive[k] && k != a && (b < 0 || v[k] < v[b])) b = k; }
        merge(a, b); }
    for (int k = 0; k < K; k++) { int r = k; while (par[r] != r) r = par[r]; par[k] = r; }
    for (int &x : lab) x = par[x];
    K = compact(lab);
    if (K > 1) { // a hub gets the block that holds more than half of its nonzeros, otherwise the coupling block K
        vector<int> cnt(K); auto vote = [&](const int *p, const int *ix, const int *ol, int s) { std::fill(cnt.begin(), cnt.end(), 0); for (int t = p[s]; t < p[s + 1]; t++) if (ol[ix[t]] < K) cnt[ol[ix[t]]]++; int b = (int) (std::max_element(cnt.begin(), cnt.end()) - cnt.begin()); return 2 * (int64_t) cnt[b] > p[s + 1] - p[s] ? b : K; };
        for (int i = 0; i < m; i++) if (hr[i]) lx[i] = vote(A.Ap, A.Ai, ly, i);
        for (int j = 0; j < n; j++) if (hc[j]) ly[j] = vote(A.Tp, A.Ti, lx, j); }
    int64_t cz = 0;
#pragma omp parallel for reduction(+ : cz) schedule(static)
    for (int i = 0; i < m; i++) for (int t = A.Ap[i]; t < A.Ap[i + 1]; t++) cz += lx[i] != ly[A.Ai[t]];
    res.K = K; res.cut = (double) cz / nz; std::copy(lx, lx + m, res.row.begin()); std::copy(ly, ly + n, res.col.begin()); return res;
}
} // namespace part
