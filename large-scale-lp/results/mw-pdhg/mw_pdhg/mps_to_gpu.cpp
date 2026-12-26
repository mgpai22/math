// CPU side of MW-PDHG: MPS -> presolve -> equilibrate -> partition -> .mwg for the GPU, and postsolve back to the MPS order.
//   mps_to_gpu convert in.mps[.gz|.bz2] out.mwg [--presolve safe|full|off] [--format auto|csr|dict] [--part on|off] [--phi .1] [--threads 8] [--neg-up error|zero|minusinf]
//   mps_to_gpu post    in.mps[.gz|.bz2] out.mwg PREFIX [--npz]     PREFIX_{x,y}.red -> PREFIX_{x,y,rc}.f64 and PREFIX.post.json
//   mps_to_gpu dump    in.mps[.gz|.bz2] out.bin                    the LP as read (used by the reader test)
// --presolve full also tightens bounds by propagation. The primal postsolve stays exact, but the prices it returns can be useless (DESIGN.md 4.2).
// Exit codes: 0 ok, 2 bad input, 5 infeasible or unbounded, 6 the presolve result differs from the .mwg file.
// .mwg: "MWGPU001", int64 header length, JSON header, zeros up to a multiple of 64, then the arrays; "at" is relative to the first array.
#include "mps.hpp"
#include "part.hpp"
#include "PSLP_API.h"
#include "PSLP_sol.h"
#include <chrono>
#include <malloc.h>
#include <sys/resource.h>
#include <unordered_map>
using namespace std;
typedef int64_t L;
static const double inf = INFINITY;
static const int SLICE = 64, SEG = 64, WINDOW = 16384; // SELL slice height; longest piece of a row that one GPU thread handles; sorting window
static const uint32_t MAXCODE = 1u << 20;

struct Opt { string presolve = "safe", format = "auto", negup = "error"; bool part = true, npz = false; double phi = .1; int threads = 8; };
struct Infeasible : runtime_error { using runtime_error::runtime_error; };
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static string num(double x) { char s[40]; if (!isfinite(x)) return x > 0 ? "1e999" : x < 0 ? "-1e999" : "null"; snprintf(s, sizeof s, "%.17g", x); return s; }
static string quote(const string &s) { string r = "\""; for (char c : s) { if (c == '"' || c == '\\') r += '\\'; if ((unsigned char) c >= ' ') r += c; } return r + "\""; }
static double peakGB() { rusage r; getrusage(RUSAGE_SELF, &r); return r.ru_maxrss / 1048576.; }
template <class F> static double sum(int n, F f) { double s = 0;
#pragma omp parallel for reduction(+ : s) schedule(static)
    for (int i = 0; i < n; i++) s += f(i);
    return s; }
static double side(double l, double u) { return max(isfinite(l) ? fabs(l) : 0., isfinite(u) ? fabs(u) : 0.); }

struct File { // closes and reports write errors
    FILE *f; string path;
    File(const string &p, const char *mode) : f(fopen(p.c_str(), mode)), path(p) { if (!f) throw mps::Error("cannot open " + p); }
    ~File() { if (f) fclose(f); }
    void put(const void *p, size_t b) { if (b && fwrite(p, 1, b, f) != b) throw mps::Error("write failed: " + path); }
    void close() { int e = fclose(f); f = nullptr; if (e) throw mps::Error("write failed: " + path); }
};
static vector<double> load(const string &p, size_t k) { File f(p, "rb"); vector<double> v(k); if (fread(v.data(), 8, k, f.f) != k || fgetc(f.f) != EOF) throw mps::Error(p + " does not hold " + to_string(k) + " doubles"); return v; }
static void store(const string &p, const double *v, size_t k) { File f(p, "wb"); f.put(v, 8 * k); f.close(); }

// ---- presolve -------------------------------------------------------------------------------------------------------------
struct Reduced { int m, n; L nz; double off; const int *Ap, *Ai; const double *Ax, *rl, *ru, *l, *u, *c; }; // view of the LP that goes to the GPU
struct Pre { // owns the PSLP object, which holds the postsolve stack
    Settings *s = nullptr; Presolver *p = nullptr;
    ~Pre() { if (p) free_presolver(p); if (s) free_settings(s); }
};
static Reduced presolve(const mps::LP &a, const Opt &o, Pre &P) {
    if (o.presolve == "off") return {a.m, a.n, (L) a.Ai.size(), a.off, a.Ap.data(), a.Ai.data(), a.Ax.data(), a.rl.data(), a.ru.data(), a.l.data(), a.u.data(), a.c.data()};
    P.s = default_settings(); if (!P.s) throw mps::Error("PSLP: out of memory");
    P.s->primal_propagation = P.s->finite_bound_tightening = o.presolve == "full"; P.s->lp_fold = P.s->verbose = false; P.s->n_threads = o.threads; P.s->max_time = inf;
    ProblemData d = {}; d.Ax = a.Ax.data(); d.Ai = a.Ai.data(); d.Ap = a.Ap.data(); d.m = a.m; d.n = a.n; d.nnz = a.Ai.size(); d.lhs = a.rl.data(); d.rhs = a.ru.data(); d.c = a.c.data(); d.lbs = a.l.data(); d.ubs = a.u.data(); d.obj_offset = a.off;
    P.p = new_presolver_from_problem(&d, P.s); if (!P.p) throw mps::Error("PSLP: out of memory");
    PresolveStatus st = run_presolver(P.p); if (st & INFEASIBLE) throw Infeasible(st == INFEASIBLE ? "INFEASIBLE" : "UNBNDORINFEAS");
    const ProblemData *r = P.p->reduced_prob; return {(int) r->m, (int) r->n, (L) r->nnz, r->obj_offset, r->Ap, r->Ai, r->Ax, r->lhs, r->rhs, r->lbs, r->ubs, r->c};
}
static string digest(const Reduced &r) {
    mps::Sha256 h; L d[3] = {r.m, r.n, r.nz}; h.add(d, 24); h.add(&r.off, 8); if (r.nz) { h.add(r.Ap, 4 * (r.m + (size_t) 1)); h.add(r.Ai, 4 * r.nz); h.add(r.Ax, 8 * r.nz); }
    h.add(r.rl, 8 * (size_t) r.m); h.add(r.ru, 8 * (size_t) r.m); h.add(r.l, 8 * (size_t) r.n); h.add(r.u, 8 * (size_t) r.n); h.add(r.c, 8 * (size_t) r.n); return h.hex();
}

// ---- matrix ---------------------------------------------------------------------------------------------------------------
struct Csr { int k; const int *p, *i; const double *x; };
struct Store { vector<int> p, i; vector<double> x; Csr view() const { return {(int) p.size() - 1, p.data(), i.data(), x.data()}; } };
static Store transpose(const Csr &A, int n) {
    Store T; L nz = A.p[A.k]; T.p.assign(n + 1, 0); T.i.resize(nz); T.x.resize(nz); for (L t = 0; t < nz; t++) T.p[A.i[t] + 1]++;
    partial_sum(T.p.begin(), T.p.end(), T.p.begin());
#pragma omp parallel
    { int t = omp_get_thread_num(), N = omp_get_num_threads(); auto cut = [&](int k) { return (int) (lower_bound(T.p.begin(), T.p.end(), (int) (nz * k / N)) - T.p.begin()); }; int lo = t ? cut(t) : 0, hi = t + 1 < N ? cut(t + 1) : n;
        vector<int> w; if (lo < hi) w.assign(T.p.begin() + lo, T.p.begin() + hi);
        for (int r = 0; r < A.k; r++) for (int s = A.p[r]; s < A.p[r + 1]; s++) { int c = A.i[s]; if (c < lo || c >= hi) continue; int q = w[c - lo]++; T.i[q] = r; T.x[q] = A.x[s]; } }
    return T;
}
// Long rows first, by degree; then the others in file order, sorted by degree only inside windows. The file order keeps neighbours close in memory.
static vector<int> byDegree(const Csr &A) {
    vector<int> o(A.k); iota(o.begin(), o.end(), 0); auto deg = [&](int r) { return A.p[r + 1] - A.p[r]; }; auto more = [&](int a, int b) { return deg(a) > deg(b); };
    auto mid = stable_partition(o.begin(), o.end(), [&](int r) { return deg(r) > SEG; }); stable_sort(o.begin(), mid, more); 
    for (size_t b = mid - o.begin(); b < o.size(); b += WINDOW) stable_sort(o.begin() + b, o.begin() + min(o.size(), b + WINDOW), more);
    return o;
}
static vector<int> inverse(const vector<int> &o) { vector<int> r(o.size()); for (size_t i = 0; i < o.size(); i++) r[o[i]] = (int) i; return r; }

struct Dict { // signed values, most frequent first; code 0 is the padding value 0
    vector<double> val{0.}; unordered_map<double, uint32_t> code; bool ok = false;
    void build(const double *x, L nz) {
        unordered_map<double, L> all; bool full = false;
#pragma omp parallel
        { unordered_map<double, L> h; double last = 0; L run = 0; auto flush = [&] { if (run) h[last] += run; };
#pragma omp for schedule(static) nowait
            for (L t = 0; t < nz; t++) { if (full) continue; if (x[t] == last) { run++; continue; } flush(); last = x[t]; run = 1; if (h.size() >= MAXCODE) {
#pragma omp atomic write
                full = true; } }
            flush();
#pragma omp critical
            for (auto &e : h) all[e.first] += e.second; }
        if (full || all.size() >= MAXCODE) return;
        vector<pair<L, double>> v; for (auto &e : all) v.push_back({-e.second, e.first});
        sort(v.begin(), v.end()); for (auto &e : v) { code[e.second] = (uint32_t) val.size(); val.push_back(e.second); }
        ok = true;
    }
};
struct Layout { vector<int> lp, sp, ci; vector<double> va; vector<uint32_t> cc; vector<uint16_t> vl; L stored = 0; };
// rows longer than SEG are cut into segments: lp[r]..lp[r+1] are the segments of long row r, then one segment per short row
static Layout segments(const Csr &A, const vector<int> &ord, vector<int> &beg, vector<int> &len) {
    Layout O; auto deg = [&](int r) { return A.p[ord[r] + 1] - A.p[ord[r]]; }; int nl = 0; while (nl < A.k && deg(nl) > SEG) nl++;
    O.lp.assign(1, 0); for (int r = 0; r < nl; r++) O.lp.push_back(O.lp.back() + (deg(r) + SEG - 1) / SEG);
    size_t ns = (size_t) O.lp.back() + (A.k - nl); beg.resize(ns); len.resize(ns); size_t s = 0;
    for (int r = 0; r < A.k; r++) for (int b = A.p[ord[r]], e = A.p[ord[r] + 1], first = 1; first || b < e; b += SEG, first = 0) { beg[s] = b; len[s++] = min(SEG, e - b); }
    return O;
}
static L padded(const vector<int> &len) { L t = 0; for (size_t s = 0; s < len.size(); s += SLICE) t += (L) SLICE * *max_element(len.begin() + s, len.begin() + min(len.size(), s + SLICE)); return t; }
static Layout layout(const Csr &A, const vector<int> &ord, const vector<int> &pos, const Dict *D) { // pos: position of each column in the file
    vector<int> beg, len; Layout O = segments(A, ord, beg, len); size_t ns = beg.size();
    if (!D) { O.sp.assign(1, 0); for (int k : len) O.sp.push_back(O.sp.back() + k);
        O.stored = O.sp.back(); O.ci.resize(O.stored); O.va.resize(O.stored);
#pragma omp parallel for schedule(static)
        for (size_t s = 0; s < ns; s++) for (int k = 0; k < len[s]; k++) { O.ci[O.sp[s] + k] = pos[A.i[beg[s] + k]]; O.va[O.sp[s] + k] = A.x[beg[s] + k]; }
        return O; }
    O.stored = padded(len); if (O.stored > INT32_MAX) throw mps::Error("the padded matrix has more than 2^31 entries; use --format csr");
    O.sp.assign(1, 0); for (size_t s = 0; s < ns; s += SLICE) O.sp.push_back(O.sp.back() + SLICE * *max_element(len.begin() + s, len.begin() + min(ns, s + SLICE)));
    O.cc.assign(O.stored, 0); O.vl.assign(O.stored, 0);
#pragma omp parallel for schedule(static)
    for (size_t s = 0; s < ns; s++) { L b = O.sp[s / SLICE] + (L) (s % SLICE); double last = 0; uint32_t c = 0;
        for (int k = 0; k < len[s]; k++, b += SLICE) { double x = A.x[beg[s] + k]; if (x != last) { last = x; c = D->code.at(x); } O.cc[b] = (uint32_t) pos[A.i[beg[s] + k]] | c >> 16 << 28; O.vl[b] = (uint16_t) c; } }
    return O;
}
// 10 rounds of Ruiz scaling in the max norm; empty rows and columns keep factor 1
static void ruiz(const Csr &A, const Csr &T, vector<double> &dr, vector<double> &dc) {
    dr.assign(A.k, 1); dc.assign(T.k, 1); vector<double> a(A.k), b(T.k);
    for (int it = 0; it < 10; it++) {
#pragma omp parallel
        {
#pragma omp for schedule(guided)
            for (int i = 0; i < A.k; i++) { double z = 0; for (int t = A.p[i]; t < A.p[i + 1]; t++) z = max(z, fabs(A.x[t]) * dr[i] * dc[A.i[t]]); a[i] = z; }
#pragma omp for schedule(guided)
            for (int j = 0; j < T.k; j++) { double z = 0; for (int t = T.p[j]; t < T.p[j + 1]; t++) z = max(z, fabs(T.x[t]) * dr[T.i[t]] * dc[j]); b[j] = z; }
        }
        for (int i = 0; i < A.k; i++) if (a[i] > 0) dr[i] /= sqrt(a[i]);
        for (int j = 0; j < T.k; j++) if (b[j] > 0) dc[j] /= sqrt(b[j]);
    }
}

// ---- convert --------------------------------------------------------------------------------------------------------------
struct Array { string name, type; L count; size_t bytes; const void *p; };
static void convert(const string &in, const string &out, const Opt &o, mps::NegUp nu) {
    double t0 = now(), t; string times; auto lap = [&](const char *w) { double e = now(); times += string(times.empty() ? "" : ", ") + quote(w) + ": " + num(round(1000 * (e - t)) / 1000); fprintf(stderr, "[%7.2fs] %s\n", e - t0, w); t = e; }; t = t0;
    mps::LP a = mps::read(in, o.threads, nu); lap("read"); int M = a.m, N = a.n; L NZ = (L) a.Ai.size();
    double b2 = sqrt(sum(M, [&](int i) { double z = side(a.rl[i], a.ru[i]); return z * z; })), c2 = sqrt(sum(N, [&](int j) { return a.c[j] * a.c[j]; }));
    Pre P; Reduced r = presolve(a, o, P); if (P.p) { string nm = a.name, sha = a.sha; bool mx = a.max; L z = a.zeros, q = a.integers; a = mps::LP(); a.name = nm; a.sha = sha; a.max = mx; a.zeros = z; a.integers = q; malloc_trim(0); } lap("presolve");
    static const int none[1] = {0}; if (!r.nz) r.Ap = none; vector<int> zero; if (!r.nz && r.m) { zero.assign(r.m + 1, 0); r.Ap = zero.data(); }
    string red = digest(r); lap("hash");
    Csr A = {r.m, r.Ap, r.Ai, r.Ax}; Store Ts = transpose(A, r.n); Csr T = Ts.view(); vector<double> dr, dc; ruiz(A, T, dr, dc); lap("equilibrate");
    part::Result pt; pt.row.assign(r.m, 0); pt.col.assign(r.n, 0); if (o.part && r.nz) pt = part::run({r.m, r.n, A.p, A.i, T.p, T.i}, o.phi); lap("partition");
    vector<int> ro = byDegree(A), co = byDegree(T), rp = inverse(ro), cp = inverse(co); Dict D; bool dict = false; string why = "requested";
    if (o.format != "csr") { vector<int> x, y; D.build(r.Ax, r.nz); L pad = 0; bool dims = r.m < (1 << 28) && r.n < (1 << 28);
        if (D.ok && dims) { segments(A, ro, x, y); pad = padded(y); segments(T, co, x, y); pad += padded(y); }
        bool can = D.ok && dims && pad <= 2 * (L) INT32_MAX; dict = can && (o.format == "dict" || pad < 2.5 * r.nz);
        if (o.format == "dict" && !can) throw mps::Error("--format dict needs fewer than 2^20 distinct values and fewer than 2^28 rows and columns");
        why = !D.ok ? "2^20 or more distinct values" : !dims ? "2^28 or more rows or columns" : "SELL padding " + num(round(1000. * pad / max<L>(1, 2 * r.nz)) / 1000 - 1); }
    Layout R = layout(A, ro, cp, dict ? &D : nullptr), C = layout(T, co, rp, dict ? &D : nullptr); lap("layout");
    auto perm = [](const double *v, const vector<int> &q) { vector<double> z(q.size()); for (size_t i = 0; i < q.size(); i++) z[i] = v[q[i]]; return z; }; auto permi = [](const vector<int> &v, const vector<int> &q) { vector<int> z(q.size()); for (size_t i = 0; i < q.size(); i++) z[i] = v[q[i]]; return z; };
    vector<double> rl = perm(r.rl, ro), ru = perm(r.ru, ro), l = perm(r.l, co), u = perm(r.u, co), c = perm(r.c, co), Dr = perm(dr.data(), ro), Dc = perm(dc.data(), co); vector<int> lr = permi(pt.row, ro), lc = permi(pt.col, co);
    vector<Array> v; auto add = [&](const string &n, const char *ty, const auto &z) { v.push_back({n, ty, (L) z.size(), z.size() * sizeof(z[0]), z.data()}); };
    add("row_perm", "<i4", ro); add("col_perm", "<i4", co); add("rl", "<f8", rl); add("ru", "<f8", ru); add("l", "<f8", l); add("u", "<f8", u); add("c", "<f8", c); add("dr", "<f8", Dr); add("dc", "<f8", Dc); add("row_lab", "<i4", lr); add("col_lab", "<i4", lc);
    for (int k = 0; k < 2; k++) { const Layout &q = k ? C : R; string s = k ? "C_" : "R_"; add(s + "lp", "<i4", q.lp); add(s + "sp", "<i4", q.sp); if (dict) add(s + "ci", "<u4", q.cc), add(s + "vl", "<u2", q.vl); else add(s + "ci", "<i4", q.ci), add(s + "va", "<f8", q.va); }
    if (dict) add("dict", "<f8", D.val);
    string h = "{\"version\": 1, \"name\": " + quote(a.name) + ", \"sense\": " + (a.max ? "\"max\"" : "\"min\"") + ", \"m\": " + to_string(r.m) + ", \"n\": " + to_string(r.n) + ", \"nnz\": " + to_string(r.nz) + ", \"offset\": " + num(r.off)
        + ",\n \"orig\": {\"m\": " + to_string(M) + ", \"n\": " + to_string(N) + ", \"nnz\": " + to_string(NZ) + ", \"b2\": " + num(b2) + ", \"c2\": " + num(c2) + ", \"explicit_zeros\": " + to_string(a.zeros) + ", \"integer_columns\": " + to_string(a.integers) + "}"
        + ",\n \"format\": " + (dict ? "\"dict\"" : "\"csr\"") + ", \"format_reason\": " + quote(why) + ", \"stored\": " + to_string(R.stored + C.stored) + ", \"values\": " + to_string(D.ok ? D.val.size() - 1 : 0)
        + ",\n \"presolve\": " + quote(o.presolve) + ", \"neg_up\": " + quote(o.negup) + ", \"threads\": " + to_string(o.threads) + ", \"mps_sha256\": " + quote(a.sha) + ", \"red_sha256\": " + quote(red)
        + ",\n \"K\": " + to_string(pt.K) + ", \"part\": {\"on\": " + (o.part ? "true" : "false") + ", \"phi\": " + num(o.phi) + ", \"modularity\": " + num(pt.modularity) + ", \"cut\": " + num(pt.cut) + ", \"hubs\": " + to_string(pt.hubs) + "}"
        + ",\n \"seconds\": {" + times + "}, \"peak_rss_gb\": " + num(round(100 * peakGB()) / 100) + ",\n \"arrays\": [";
    size_t at = 0; for (size_t k = 0; k < v.size(); k++) { h += string(k ? "," : "") + "\n  {\"name\": " + quote(v[k].name) + ", \"dtype\": " + quote(v[k].type) + ", \"count\": " + to_string(v[k].count) + ", \"at\": " + to_string(at) + "}"; at += (v[k].bytes + 63) / 64 * 64; }
    h += "]}\n"; h.resize((16 + h.size() + 63) / 64 * 64 - 16, ' ');
    File f(out, "wb"); f.put("MWGPU001", 8); L hl = (L) h.size(); f.put(&hl, 8); f.put(h.data(), h.size()); static const char pad[64] = {0};
    for (auto &x : v) { f.put(x.p, x.bytes); f.put(pad, (64 - x.bytes % 64) % 64); }
    f.close(); lap("write");
    fprintf(stderr, "%s: %d x %d, %lld nonzeros -> %d x %d, %lld; %s (%s), K=%d, cut %.4f, peak %.1f GB\n", a.name.c_str(), M, N, (long long) NZ, r.m, r.n, (long long) r.nz, dict ? "dict" : "csr", why.c_str(), pt.K, pt.cut, peakGB());
}

// ---- postsolve ------------------------------------------------------------------------------------------------------------
static string field(const string &h, const string &key) { // scalar field of the JSON header written by convert
    size_t p = h.find("\"" + key + "\": "); if (p == string::npos) throw mps::Error("the .mwg header has no field " + key);
    p += key.size() + 4; if (h[p] == '"') return h.substr(p + 1, h.find('"', p + 1) - p - 1);
    return h.substr(p, h.find_first_of(",}", p) - p);
}
static string header(const string &p) { File f(p, "rb"); char g[8]; L k; if (fread(g, 1, 8, f.f) != 8 || memcmp(g, "MWGPU001", 8) || fread(&k, 8, 1, f.f) != 1 || k < 0 || k > (1 << 24)) throw mps::Error(p + " is not a .mwg file"); string h(k, 0); if (fread(&h[0], 1, k, f.f) != (size_t) k) throw mps::Error(p + " is cut off"); return h; }
static vector<double> reducedCost(int m, int n, const int *Ap, const int *Ai, const double *Ax, const double *c, const double *y) {
    vector<double> z(c, c + n); for (int i = 0; i < m; i++) if (y[i] != 0) for (int t = Ap[i]; t < Ap[i + 1]; t++) z[Ai[t]] -= Ax[t] * y[i];
    return z; }
static void npz(const string &path, const vector<pair<string, const vector<double> *>> &v, const string &meta) { // uncompressed zip of .npy members (below 4 GiB)
    File f(path, "wb"); string dir; uint32_t at = 0; uint16_t cnt = 0; auto le = [](string &s, uint64_t x, int b) { while (b--) s += (char) x, x >>= 8; };
    auto member = [&](const string &nm, const string &descr, const string &shape, const void *p, size_t bytes) {
        string h = "{'descr': '" + descr + "', 'fortran_order': False, 'shape': " + shape + ", }"; h.resize((10 + h.size() + 1 + 63) / 64 * 64 - 11, ' '); h += '\n'; string npy("\x93NUMPY\x01\x00", 8); le(npy, h.size(), 2); npy += h;
        size_t tot = npy.size() + bytes; if (tot + at > 0xF0000000u) throw mps::Error("--npz: file above 4 GiB");
        uint32_t crc = (uint32_t) crc32(crc32(0, (const Bytef *) npy.data(), (uInt) npy.size()), (const Bytef *) p, (uInt) bytes); string z; le(z, 20, 2); le(z, 0, 2); le(z, 0, 2); le(z, 0, 2); le(z, 0x21, 2); le(z, crc, 4); le(z, tot, 4); le(z, tot, 4); le(z, nm.size(), 2); le(z, 0, 2);
        string loc = "PK\3\4" + z + nm; f.put(loc.data(), loc.size()); f.put(npy.data(), npy.size()); f.put(p, bytes);
        dir += "PK\1\2"; le(dir, 20, 2); dir += z; le(dir, 0, 2); le(dir, 0, 2); le(dir, 0, 2); le(dir, 0, 4); le(dir, at, 4); dir += nm; at += (uint32_t) (loc.size() + tot); cnt++; };
    for (auto &e : v) member(e.first + ".npy", "<f8", "(" + to_string(e.second->size()) + ",)", e.second->data(), 8 * e.second->size());
    vector<uint32_t> u(meta.begin(), meta.end()); member("meta.npy", "<U" + to_string(u.size()), "()", u.data(), 4 * u.size());
    f.put(dir.data(), dir.size()); string e = "PK\5\6"; le(e, 0, 4); le(e, cnt, 2); le(e, cnt, 2); le(e, dir.size(), 4); le(e, at, 4); le(e, 0, 2); f.put(e.data(), e.size()); f.close();
}
static int post(const string &in, const string &mwg, const string &pre, Opt o) {
    double t0 = now(); string h = header(mwg); o.presolve = field(h, "presolve"); o.negup = field(h, "neg_up"); o.threads = stoi(field(h, "threads")); omp_set_num_threads(o.threads);
    mps::LP a = mps::read(in, o.threads, o.negup == "zero" ? mps::NegUp::zero : o.negup == "minusinf" ? mps::NegUp::minusinf : mps::NegUp::error);
    if (a.sha != field(h, "mps_sha256")) throw mps::Error(in + " is not the file that " + mwg + " was made from (SHA-256 differs)");
    Pre P; Reduced r = presolve(a, o, P); if (digest(r) != field(h, "red_sha256")) { fprintf(stderr, "error: presolve gave another reduced LP than the one in %s; run convert and post with --threads 1\n", mwg.c_str()); return 6; }
    vector<double> x = load(pre + "_x.red", r.n), y = load(pre + "_y.red", r.m);
    if (P.p) { vector<double> z = reducedCost(r.m, r.n, r.Ap, r.Ai, r.Ax, r.c, y.data()); if (!postsolve(P.p, x.data(), y.data(), z.data())) throw mps::Error("PSLP postsolve failed"); x.assign(P.p->sol->x, P.p->sol->x + a.n); y.assign(P.p->sol->y, P.p->sol->y + a.m); }
    // exact row signs; reduced cost from the final prices
    L xc = 0, yc = 0; double xm = 0, ym = 0;
    for (int i = 0; i < a.m; i++) if ((y[i] > 0 && a.rl[i] == -inf) || (y[i] < 0 && a.ru[i] == inf)) { yc++; ym = max(ym, fabs(y[i])); y[i] = 0; }
    vector<double> rc = reducedCost(a.m, a.n, a.Ap.data(), a.Ai.data(), a.Ax.data(), a.c.data(), y.data()), box(a.n);
    double d2 = 0, di = 0, du = a.off, b2 = 0, c2 = 0;
    for (int i = 0; i < a.m; i++) { double b = side(a.rl[i], a.ru[i]); b2 += b * b; du += y[i] > 0 ? y[i] * a.rl[i] : y[i] < 0 ? y[i] * a.ru[i] : 0; }
    for (int j = 0; j < a.n; j++) { double z = rc[j], s = z > 0 ? a.l[j] : a.u[j]; c2 += a.c[j] * a.c[j]; if (z == 0) continue; if (isfinite(s)) du += z * s; else { d2 += z * z; di = max(di, fabs(z)); } }
    struct Primal { double p, rel, inf, gap; };
    auto primal = [&](const vector<double> &v) { double p = a.off, s2 = 0, mx = 0; auto viol = [&](double z) { if (z > 0) s2 += z * z, mx = max(mx, z); };
        for (int i = 0; i < a.m; i++) { double s = 0; for (int t = a.Ap[i]; t < a.Ap[i + 1]; t++) s += a.Ax[t] * v[a.Ai[t]]; viol(max(a.rl[i] - s, s - a.ru[i])); }
        for (int j = 0; j < a.n; j++) { p += a.c[j] * v[j]; viol(max(a.l[j] - v[j], v[j] - a.u[j])); }
        return Primal{p, sqrt(s2) / (1 + sqrt(b2)), mx, fabs(p - du) / (1 + fabs(p) + fabs(du))}; };
    // A substituted column can leave its box by about the residual. Moving it back is right unless its cost is so large that the objective suffers.
    for (int j = 0; j < a.n; j++) { box[j] = min(max(x[j], a.l[j]), a.u[j]); if (box[j] != x[j]) { xc++; xm = max(xm, fabs(box[j] - x[j])); } }
    Primal q = primal(box); bool inBox = true; if (xc) { Primal raw = primal(x); if (max(raw.rel, raw.gap) < max(q.rel, q.gap)) q = raw, inBox = false; else x.swap(box); }
    store(pre + "_x.f64", x.data(), a.n); store(pre + "_y.f64", y.data(), a.m); store(pre + "_rc.f64", rc.data(), a.n); double sg = a.max ? -1 : 1;
    string j = "{\"sense\": " + quote(a.max ? "max" : "min") + ", \"primal_obj\": " + num(sg * q.p) + ", \"dual_obj\": " + num(sg * du) + ", \"pr_rel\": " + num(q.rel) + ", \"du_rel\": " + num(sqrt(d2) / (1 + sqrt(c2))) + ", \"gap_rel\": " + num(q.gap)
        + ", \"pr_inf\": " + num(q.inf) + ", \"du_inf\": " + num(di) + ", \"x_outside\": [" + to_string(xc) + ", " + num(xm) + "], \"x_in_box\": " + (inBox ? "true" : "false") + ", \"y_clipped\": [" + to_string(yc) + ", " + num(ym) + "], \"seconds\": " + num(round(1000 * (now() - t0)) / 1000) + "}\n";
    File f(pre + ".post.json", "wb"); f.put(j.data(), j.size()); f.close(); fputs(j.c_str(), stdout);
    if (o.npz) npz(pre + "_sol.npz", {{"x", &x}, {"y", &y}, {"rc", &rc}}, j);
    return 0;
}

static void dump(const string &in, const string &out, int threads, mps::NegUp nu) { // int64 m,n,nnz,max; f8 offset; i4 Ap,Ai; f8 Ax,rl,ru,l,u,c
    mps::LP a = mps::read(in, threads, nu); File f(out, "wb"); L h[4] = {a.m, a.n, (L) a.Ai.size(), a.max}; f.put(h, 32); f.put(&a.off, 8); f.put(a.Ap.data(), 4 * a.Ap.size()); f.put(a.Ai.data(), 4 * a.Ai.size());
    for (auto *v : {&a.Ax, &a.rl, &a.ru, &a.l, &a.u, &a.c}) f.put(v->data(), 8 * v->size());
    f.close();
}

int main(int argc, char **argv) {
    const char *use = "usage: mps_to_gpu convert in.mps out.mwg [--presolve safe|full|off] [--format auto|csr|dict] [--part on|off] [--phi .1] [--threads 8] [--neg-up error|zero|minusinf]\n"
                      "       mps_to_gpu post in.mps out.mwg PREFIX [--npz]\n       mps_to_gpu dump in.mps out.bin [--threads 8] [--neg-up ...]\n";
    try {
        Opt o; vector<string> pos; mps::NegUp nu = mps::NegUp::error;
        for (int a = 1; a < argc; a++) { string s = argv[a]; if (s.rfind("--", 0)) { pos.push_back(s); continue; } if (s == "--npz") { o.npz = true; continue; }
            if (a + 1 == argc) throw mps::Error("option " + s + " needs a value");
            string v = argv[++a]; auto one = [&](initializer_list<const char *> l) { for (auto x : l) if (v == x) return v; throw mps::Error("bad value '" + v + "' for " + s); };
            if (s == "--presolve") o.presolve = one({"safe", "full", "off"}); else if (s == "--format") o.format = one({"auto", "csr", "dict"}); else if (s == "--part") o.part = one({"on", "off"}) == "on"; else if (s == "--phi") o.phi = stod(v);
            else if (s == "--threads") o.threads = max(1, stoi(v)); else if (s == "--neg-up") { o.negup = one({"error", "zero", "minusinf"}); nu = v == "zero" ? mps::NegUp::zero : v == "minusinf" ? mps::NegUp::minusinf : mps::NegUp::error; } else throw mps::Error("unknown option " + s); }
        omp_set_num_threads(o.threads);
        if (pos.size() == 3 && pos[0] == "convert") return convert(pos[1], pos[2], o, nu), 0;
        if (pos.size() == 4 && pos[0] == "post") return post(pos[1], pos[2], pos[3], o);
        if (pos.size() == 3 && pos[0] == "dump") return dump(pos[1], pos[2], o.threads, nu), 0;
        fputs(use, stderr); return 2;
    } catch (const Infeasible &e) { printf("{\"status\": \"%s\"}\n", e.what()); fprintf(stderr, "presolve: %s\n", e.what()); return 5;
    } catch (const exception &e) { fprintf(stderr, "error: %s\n", e.what()); return strstr(e.what(), ": INFEASIBLE,") ? 5 : 2; }
}
