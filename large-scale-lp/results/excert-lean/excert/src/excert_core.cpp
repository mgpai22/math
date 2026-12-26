// excert_core: reads an MPS file as exact decimals, scans it for contradictions and lifts floating-point points to exact
// witnesses. The verifiers in ../verify share no code with it.
#include <sys/stat.h>
#include <fstream>
#include <memory>
#include "kernel.hpp"
#include "scan.hpp"

using namespace excert;

struct Json {
    std::string s = "{";
    bool first = true;
    static std::string esc(sv t) {
        std::string o = "\"";
        for (unsigned char c : t) {
            if (c == '"' || c == '\\') o += '\\', o += char(c);
            else if (c < 32 || c > 126) { char b[8]; snprintf(b, 8, "\\u%04x", c); o += b; }
            else o += char(c);
        }
        return o + "\"";
    }
    Json& raw(const std::string& k, const std::string& v) { s += (first ? "" : ",") + esc(k) + ":" + v; first = false; return *this; }
    Json& str(const std::string& k, sv v) { return raw(k, esc(v)); }
    Json& num(const std::string& k, double v) { char b[40]; snprintf(b, 40, "%.17g", v); return raw(k, std::isfinite(v) ? b : "null"); }
    Json& sec(const std::string& k, double v) { char b[40]; snprintf(b, 40, "%.3f", v); return raw(k, b); }
    Json& num(const std::string& k, u64 v) { return raw(k, std::to_string(v)); }
    Json& flag(const std::string& k, bool v) { return raw(k, v ? "true" : "false"); }
    /// exact value and a decimal with 18 places, rounded in the safe direction
    Json& exact(const std::string& k, const mpq_class& q, int dir) {
        if (bits(q.get_num()) + bits(q.get_den()) < 2000000) str(k, q.get_str());
        else raw(k, "null").num(k + "_bits", u64(bits(q.get_num()) + bits(q.get_den())));
        return str(k + "_dec", decimal_out(q, 18, dir));
    }
    std::string done() const { return s + "}"; }
};
template <class V, class F> std::string list(const V& v, F f) {
    std::string s = "[";
    for (auto& x : v) s += (s.size() > 1 ? "," : "") + f(x);
    return s + "]";
}

struct Args {
    std::string cmd, model;
    std::map<std::string, std::string> v;
    std::vector<std::string> dialect;
    Args(int c, char** a) {
        static const std::vector<std::string> known{"out", "cache", "threads", "core-max", "bits-max", "fill-max", "seconds", "x", "y", "xint", "yint", "width", "rowstat", "colstat",
            "eps", "modes", "tight", "rounds", "name", "keep", "json", "near", "releases", "blend-rounds", "centre"};
        if (c < 3) throw Rejected("usage: excert_core info|export|scan|lift-dual|lift-primal|lift-farkas|lift-unbounded|value|residual MODEL [--option value ...]");
        cmd = a[1], model = a[2];
        for (int i = 3; i < c; i++) {
            std::string k = a[i];
            if (k.rfind("--", 0) || i + 1 == c) throw Rejected("bad option " + k);
            k = k.substr(2);
            if (k == "dialect") { dialect.push_back(a[++i]); continue; }
            if (std::find(known.begin(), known.end(), k) == known.end()) throw Rejected("unknown option --" + k);
            v[k] = a[++i];
        }
    }
    bool has(const char* k) const { return v.count(k); }
    std::string get(const char* k, const std::string& d = "") const { auto i = v.find(k); return i == v.end() ? d : i->second; }
    double num(const char* k, double d) const { return has(k) ? std::stod(v.at(k)) : d; }
};

static double peak_mb() {  // ru_maxrss survives exec, so it can belong to the parent
    std::ifstream f("/proc/self/status");
    for (std::string l; std::getline(f, l);) if (!l.rfind("VmHWM:", 0)) return std::stod(l.substr(6)) / 1024;
    return 0;
}
template <class T> void dump(const std::string& p, const std::vector<T>& v) {
    FILE* f = fopen(p.c_str(), "wb");
    if (!f || (v.size() && fwrite(v.data(), sizeof(T), v.size(), f) != v.size()) || fclose(f)) throw std::runtime_error("cannot write " + p);
}
static std::vector<double> sides(const Model& M, const std::vector<Id>& v, double inf) {
    std::vector<double> d(v.size());
    for (size_t i = 0; i < v.size(); i++) d[i] = v[i] == NOID ? inf : M.lit.near[v[i]];
    return d;
}
static std::vector<int8_t> read_status(const std::string& p, size_t n) {
    std::vector<int8_t> v(n);
    FILE* f = fopen(p.c_str(), "rb");
    bool ok = f && fread(v.data(), 1, n, f) == n && fgetc(f) == EOF;
    if (f) fclose(f);
    for (int8_t s : v) ok &= s >= 0 && s <= 4;
    if (!ok) throw Rejected(p + " is not a basis status file with " + std::to_string(n) + " bytes");
    return v;
}

static void info(const Model& M, Json& J) {
    const Literals& L = M.lit;
    u64 fr = 0, lo = 0, lo0 = 0, up = 0, bx = 0, fx = 0, cross = 0;
    for (u32 j = 0; j < M.n(); j++) {
        Id a = M.cl[j], b = M.cu[j];
        if (a == NOID && b == NOID) fr++;
        else if (b == NOID) lo++, lo0 += a == 0;
        else if (a == NOID) up++;
        else if (a == b) fx++;
        else bx++, cross += L.value[a] > L.value[b];
    }
    u64 e = 0, r2 = 0, freer = 0, unit = 0;
    for (u32 i = 0; i < M.m(); i++) {
        Id a = M.rl[i], b = M.ru[i];
        if (a == NOID && b == NOID) freer++;
        else if (a == b) e++;
        else if (a != NOID && b != NOID) r2++;
    }
    std::vector<uint8_t> used(L.size(), 0);
    std::vector<u32> deg(M.m(), 0);
    u32 dc = 0;
    u64 ec = 0;
    for (u32 j = 0; j < M.n(); j++) {
        ec += M.A.start[j + 1] == M.A.start[j];
        dc = std::max(dc, u32(M.A.start[j + 1] - M.A.start[j]));
        for (u64 p = M.A.start[j]; p < M.A.start[j + 1]; p++) used[M.A.val[p]] = 1, deg[M.A.idx[p]]++, unit += std::fabs(L.near[M.A.val[p]]) == 1;
    }
    std::vector<mpq_class> abs_;
    u64 sg = 0, on = 0, er = 0;
    for (size_t k = 0; k < L.size(); k++) if (used[k]) sg++, abs_.push_back(abs(L.value[k]));
    std::sort(abs_.begin(), abs_.end());
    abs_.erase(std::unique(abs_.begin(), abs_.end()), abs_.end());
    for (Id c : M.cost) on += c != 0;
    u32 dr = 0;
    for (u32 d : deg) dr = std::max(dr, d), er += !d;
    J.str("name", M.name).num("rows", u64(M.m())).num("cols", u64(M.n())).num("nnz", u64(M.A.idx.size())).num("obj_nnz", on).str("sense", M.maximise ? "max" : "min").str("offset", M.offset.get_str())
        .num("free", fr).num("lower_only", lo).num("lower_only_at_zero", lo0).num("upper_only", up).num("boxed", bx).num("fixed", fx).num("crossed_bounds", cross)
        .num("equality_rows", e).num("range_rows", r2).num("free_rows", freer).num("empty_rows", er).num("empty_cols", ec).num("max_row_degree", u64(dr)).num("max_col_degree", u64(dc))
        .num("distinct_abs_A", u64(abs_.size())).num("distinct_signed_A", sg).num("unit_A", unit).num("distinct_numbers", u64(L.size()));
    if (!abs_.empty()) J.str("min_abs_A", abs_[0].get_str()).str("max_abs_A", abs_.back().get_str());
}

static Limits limits(const Args& A) {
    Limits l;
    l.threads = int(A.num("threads", 1));
    l.core_max = u32(A.num("core-max", l.core_max)), l.bits_max = u64(A.num("bits-max", double(l.bits_max))), l.fill_max = u64(A.num("fill-max", double(l.fill_max)));
    l.seconds = A.num("seconds", l.seconds), l.near = A.num("near", l.near), l.releases = int(A.num("releases", l.releases)), l.blend_rounds = int(A.num("blend-rounds", l.blend_rounds));
    return l;
}
static std::string attempt_json(const Attempt& a) {
    Json j;
    j.str("how", a.how);
    if (!a.fail.empty()) j.str("fail", a.fail);
    if (a.snap.rows)
        j.num("equalities", a.snap.rows).num("peeled", a.snap.peeled).num("core", a.snap.core).num("core_cols", a.snap.core_cols).num("pivots", a.snap.pivots).num("dependent", a.snap.dependent)
            .num("fill", a.snap.fill).num("blocks", a.snap.blocks).num("largest_block", a.snap.largest).num("digits", a.snap.digits).num("moved", a.snap.moved).num("move", a.snap.move).num("growth_log2", a.snap.growth).num("refinements", a.snap.refinements)
            .num("promoted", a.promoted).num("released", a.released).num("rounds", a.rounds).sec("sec_peel", a.snap.sec_peel).sec("sec_lu", a.snap.sec_lu).sec("sec_solve", a.snap.sec_solve);
    j.num("violated", a.violated).num("box", a.box).num("worst", a.worst).num("t", a.t).sec("seconds", a.seconds);
    return j.done();
}
static void lift_json(Json& J, const Lift& l) {
    J.str("status", l.name()).raw("attempts", list(l.log, attempt_json));
    if (l.ok()) {
        u64 nz = 0;
        for (size_t k = 0; k < l.z.size(); k++) nz += !l.z.zero(k);
        J.num("nonzeros", nz).num("rational_entries", u64(l.z.rationals())).num("max_denominator_bits", u64(l.z.max_bits()));
    }
}

/// runs the attempts in order until one succeeds
static Lift run_kernel(const System& S, const Limits& lim, const Args& A, const std::string& hat, const std::string& mid, const std::vector<int8_t>& con, const std::vector<int8_t>& var, const std::vector<Id>* pin) {
    Kernel K(S, lim);
    Lift out;
    std::vector<double> zhat = read_f64(hat, S.n());
    std::string modes = A.get("modes", "as_is,vertex,snap,tight,blend") + ",";
    for (size_t b = 0, e; !out.ok() && out.status != Lift::FARKAS && (e = modes.find(',', b)) != std::string::npos; b = e + 1) {
        std::string m = modes.substr(b, e - b);
        int rounds = int(A.num("rounds", 12));
        if (m == "as_is") K.as_is(zhat, out);
        else if (m == "vertex") { if (!con.empty() && !var.empty()) K.vertex(zhat, con.data(), var.data(), pin, 0, rounds, out); }
        else if (m == "snap") {  // equalities only, with the point itself as the interior point: enough if it has slack elsewhere
            K.blend(zhat, zhat, std::vector<double>(S.m(), 0), out);
            out.log.back().how = "snap";
        } else if (m == "tight") {
            if (A.has("tight")) K.vertex(zhat, nullptr, nullptr, pin, A.num("tight", 1e-9), rounds, out);
            else for (double t : {1e-9, 1e-7}) if (!out.ok() && out.status != Lift::FARKAS) K.vertex(zhat, nullptr, nullptr, pin, t, rounds, out);
        } else if (m == "blend") {
            if (mid.empty()) continue;
            std::vector<double> w = A.has("width") ? read_f64(A.get("width"), S.m()) : std::vector<double>(S.m(), 1e-6);
            K.blend(zhat, read_f64(mid, S.n()), w, out);
        } else throw Rejected("unknown mode " + m);
    }
    return out;
}

static void ray_json(Json& J, const Model& M, const std::vector<std::pair<u32, mpq_class>>& ray) {
    J.num("support", u64(ray.size()));
    std::vector<std::pair<u32, mpq_class>> head(ray.begin(), ray.begin() + std::min<size_t>(ray.size(), 20));
    J.raw("rows", list(head, [&](auto& e) { return Json().num("index", u64(e.first)).str("name", M.rows.at(e.first)).str("multiplier", e.second.get_str()).done(); }));
}
/// writes the witness and its exact Farkas value. Tries both signs. Returns true if it proves infeasibility.
static bool farkas_out(Json& J, const Model& M, Point y, int threads, const std::string& stem) {
    DualValue v = dual_value(M, y, false, threads);
    J.num("sign_failures", v.bad_rows + v.bad_cols).exact("farkas_value", v.D, -1).exact("norm1", v.norm1, 1);
    bool ok = !v.bad_rows && !v.bad_cols && v.D > 0;
    if (ok) { mpq_class e = v.D / v.norm1; J.exact("eps_lo", e, -1); }
    J.flag("proves_infeasible", ok);
    y.write(stem);
    return ok;
}

static int run(int argc, char** argv) {
    Args A(argc, argv);
    Dialect D;
    for (auto& d : A.dialect) {
        size_t b = 0;
        while (b < d.size()) { size_t e = std::min(d.find(',', b), d.size()); D.set(d.substr(b, e - b)); b = e + 1; }
    }
    Limits lim = limits(A);
    const std::string out = A.get("out", ".");
    mkdir(out.c_str(), 0777);
    Json J;
    double t0 = now();
    Model M;
    struct stat sb;
    if (A.has("cache") && !stat(A.get("cache").c_str(), &sb)) load_model(M, A.get("cache")), J.str("source", "cache");
    else {
        read_mps(M, A.model, D);
        J.str("source", A.model);
        if (A.has("cache")) save_model(M, A.get("cache"));
    }
    M.lit.near.shrink_to_fit();
    J.str("command", A.cmd).str("dialect", D.text()).str("format", M.format).num("m", u64(M.m())).num("n", u64(M.n())).num("nonzeros_A", u64(M.A.idx.size())).sec("sec_read", now() - t0);
    J.raw("counts", list(M.count, [](auto& e) { return "[" + Json::esc(e.first) + "," + std::to_string(e.second) + "]"; }));
    J.raw("notes", list(M.notes, [](auto& s) { return Json::esc(s); }));
    t0 = now();
    int code = 0;
    if (A.cmd == "info") {
        info(M, J);
        char h[32];
        snprintf(h, 32, "%016llx", (unsigned long long)fingerprint(M));
        J.str("fingerprint", h);
    } else if (A.cmd == "export") {
        std::vector<i64> st(M.A.start.begin(), M.A.start.end());
        dump(out + "/start.i64", st), dump(out + "/index.u32", M.A.idx);
        std::vector<double> v(M.A.val.size());
        for (size_t p = 0; p < v.size(); p++) v[p] = M.lit.near[M.A.val[p]];
        dump(out + "/value.f64", v);
        dump(out + "/c.f64", sides(M, M.cost, 0)), dump(out + "/cl.f64", sides(M, M.cl, -DINF)), dump(out + "/cu.f64", sides(M, M.cu, DINF));
        dump(out + "/rl.f64", sides(M, M.rl, -DINF)), dump(out + "/ru.f64", sides(M, M.ru, DINF));
        J.num("offset", nearest(M.offset)).str("sense", M.maximise ? "max" : "min");
    } else if (A.cmd == "scan") {
        ScanStats st;
        auto f = scan(M, st, size_t(A.num("keep", 1000)));
        J.num("contradictions", u64(f.size())).num("rows_checked_exactly", st.suspicious).num("parallel_groups", st.groups).num("parallel_rows", st.grouped_rows).num("hash_collisions", st.split);
        std::map<std::string, u64> kinds;
        for (auto& x : f) kinds[x.kind]++;
        J.raw("kinds", list(kinds, [](auto& e) { return "[" + Json::esc(e.first) + "," + std::to_string(e.second) + "]"; }));
        f.resize(std::min<size_t>(f.size(), 20));
        J.raw("findings", list(f, [&](const Finding& x) {
            Json j;
            j.str("kind", x.kind);
            if (x.col != NOID) return j.num("column", u64(x.col)).str("name", M.cols.at(x.col)).str("lower", M.lit.value[M.cl[x.col]].get_str()).str("upper", M.lit.value[M.cu[x.col]].get_str()).done();
            j.exact("value", x.value, -1).exact("eps_min", x.eps, -1);
            j.raw("sides", list(x.ray, [&](auto& e) {
                Id b = e.second > 0 ? M.rl[e.first] : M.ru[e.first];
                return Json().num("index", u64(e.first)).str("name", M.rows.at(e.first)).str("multiplier", e.second.get_str()).str("pays", e.second > 0 ? "lower" : "upper").str("side", M.lit.value[b].get_str()).done();
            }));
            return j.done();
        }));
        if (!f.empty() && f[0].col == NOID) {
            Point y(M.lit, M.m());
            for (auto& [i, v] : f[0].ray) y.set(i, v);
            Json q;
            bool ok = farkas_out(q, M, y, lim.threads, out + "/" + A.get("name", "ray"));
            J.raw("ray", q.done());
            if (!ok) throw std::logic_error("scan: the ray fails its exact test");
        }
        J.str("result", f.empty() ? "no contradiction found" : f[0].col != NOID ? "INFEASIBLE_BOUNDS" : "INFEASIBLE");
    } else if (A.cmd == "lift-dual" || A.cmd == "lift-farkas") {
        const bool cost = A.cmd == "lift-dual";
        Sparse R = transpose(M.A, M.m());
        std::vector<Id> c = cost ? M.cost : std::vector<Id>(M.n(), 0), glo(M.n(), NOID), ghi(M.n(), NOID), zlo(M.m(), NOID), zhi(M.m(), NOID);
        for (u32 j = 0; j < M.n(); j++) { if (M.cl[j] == NOID) glo[j] = c[j]; if (M.cu[j] == NOID) ghi[j] = c[j]; }
        for (u32 i = 0; i < M.m(); i++) { if (M.ru[i] == NOID) zlo[i] = 0; if (M.rl[i] == NOID) zhi[i] = 0; }
        std::vector<int8_t> con, var;
        if (A.has("colstat") && A.has("rowstat")) {  // a basic column is a tight dual row; the price of a basic row is 0
            con = read_status(A.get("colstat"), M.n()), var = read_status(A.get("rowstat"), M.m());
            for (auto& s : con) s = s == 1 ? 4 : 1;
            for (auto& s : var) s = s == 1 ? 3 : 1;
        }
        System S{M.lit, M.A, R, glo, ghi, zlo, zhi};
        Lift l = run_kernel(S, lim, A, A.get("y"), A.get("yint"), con, var, &c);
        lift_json(J, l);
        const std::string stem = out + "/" + A.get("name", cost ? "y" : "ray");
        if (l.ok()) {
            if (cost) {
                DualValue v = dual_value(M, l.z, true, lim.threads);
                if (v.bad_rows || v.bad_cols) throw std::logic_error("lift: the prices fail their exact test");
                J.exact("D0", v.D, -1).exact("norm1", v.norm1, 1);
                l.z.write(stem);
            } else if (!farkas_out(J, M, l.z, lim.threads, stem)) code = 1;
        } else {
            code = 1;
            if (cost && l.status == Lift::FARKAS) {  // sum lambda_j (A_j, -c_j) is a direction of unbounded descent
                Point d(M.lit, M.n());
                mpq_class v;
                for (auto& [j, q] : l.lambda) d.set(j, q), v += q * M.lit.value[M.cost[j]];
                if (v > 0) for (auto& [j, q] : l.lambda) d.set(j, -q);
                d.write(out + "/direction");
                J.exact("direction_cost", -abs(v), 1);
            }
        }
    } else if (A.cmd == "lift-primal" || A.cmd == "lift-unbounded") {
        const bool ray = A.cmd == "lift-unbounded";
        Sparse R = transpose(M.A, M.m());
        mpq_class eps;
        if (A.has("eps") && !parse_rational(A.get("eps"), eps)) throw Rejected("--eps needs a rational number");
        if (eps < 0) throw Rejected("--eps is negative");
        std::vector<Id> rl = M.rl, ru = M.ru, cl = M.cl, cu = M.cu;
        if (ray) for (auto* v : {&rl, &ru, &cl, &cu}) for (Id& s : *v) if (s != NOID) s = 0;
        if (eps > 0) {
            std::map<Id, Id> a, b;
            const bool centre = A.has("centre");  // equalities stay at their value: that is inside the widened row, and the solve is exact
            auto shift = [&](std::vector<Id>& v, std::map<Id, Id>& seen, const mpq_class& by) {
                for (size_t i = 0; i < v.size(); i++) {
                    if (v[i] == NOID || (centre && M.rl[i] == M.ru[i])) continue;
                    auto [it, f] = seen.emplace(v[i], 0);
                    if (f) { const mpq_class q = M.lit.value[v[i]] + by; it->second = M.lit.intern(q); }
                    v[i] = it->second;
                }
            };
            shift(rl, a, -eps), shift(ru, b, eps);
        }
        std::vector<int8_t> con, var;
        if (A.has("colstat") && A.has("rowstat")) con = read_status(A.get("rowstat"), M.m()), var = read_status(A.get("colstat"), M.n());
        System S{M.lit, R, M.A, rl, ru, cl, cu};
        if (eps > 0 && A.has("centre")) S.pin_lo = &M.rl, S.pin_hi = &M.ru;  // rows without slack go to their own side, inside the widened row
        Lift l = run_kernel(S, lim, A, A.get("x"), A.get("xint"), con, var, nullptr);
        lift_json(J, l);
        const std::string stem = out + "/" + A.get("name", ray ? "d" : "x");
        if (l.ok() && ray) {
            Acc acc;
            for (u32 j = 0; j < M.n(); j++) if (!l.z.zero(j)) l.z.mul_into(acc, M.cost[j], j);
            mpq_class v;
            acc.get(v);
            J.exact("ray_cost", v, 1).flag("proves_unbounded_direction", v < 0);
            l.z.write(stem);
            code = v < 0 ? 0 : 1;
        } else if (!ray) {
            if (l.status == Lift::FARKAS && eps == 0) {
                Point y(M.lit, M.m());
                for (auto& [i, q] : l.lambda) y.set(i, q);
                Json q;
                farkas_out(q, M, y, lim.threads, out + "/ray");
                ray_json(q, M, l.lambda);
                J.raw("ray", q.done());
            }
            Point x;
            if (l.ok()) x = std::move(l.z);
            else {  // the clipped plan, exact at its own violation
                code = 1;
                x = Point(M.lit, M.n());
                std::vector<double> v = read_f64(A.get("x"), M.n());
                for (u32 j = 0; j < M.n(); j++) {
                    double a = M.cl[j] == NOID ? -DINF : M.lit.near[M.cl[j]], b = M.cu[j] == NOID ? DINF : M.lit.near[M.cu[j]];
                    if (v[j] - a <= lim.near) x.set_lit(j, M.cl[j]); else if (b - v[j] <= lim.near) x.set_lit(j, M.cu[j]); else x.set(j, v[j]);
                }
            }
            PrimalValue v = primal_value(M, R, x, lim.threads);
            if (v.bad_cols || (l.ok() && v.eps > eps)) throw std::logic_error("lift: the plan fails its exact test");
            J.exact("P", v.P, 1).num("violated_rows", v.bad_rows).exact("eps", v.eps, 1);
            if (v.worst_row != NOID) J.str("worst_row", M.rows.at(v.worst_row));
            x.write(stem);
        }
    } else if (A.cmd == "residual") {  // exact distances from every side and exact reduced costs, correctly rounded
        if (A.has("x")) {
            Point x(M.lit, M.n());
            x.read(A.get("x"));
            Sparse R = transpose(M.A, M.m());
            std::vector<double> a(M.m()), b(M.m()), c(M.n()), d(M.n());
            parallel_for(M.m(), lim.threads, 1 << 12, [&](size_t lo, size_t hi, int) {
                Acc acc;
                mpq_class q;
                for (size_t i = lo; i < hi; i++) {
                    acc.clear(), exact_dot(acc, R, u32(i), x), acc.get(q);
                    a[i] = M.rl[i] == NOID ? -DINF : nearest(M.lit.value[M.rl[i]] - q), b[i] = M.ru[i] == NOID ? DINF : nearest(M.lit.value[M.ru[i]] - q);
                }
            });
            for (u32 j = 0; j < M.n(); j++) {
                mpq_class q = x.get(j);
                c[j] = M.cl[j] == NOID ? -DINF : nearest(M.lit.value[M.cl[j]] - q), d[j] = M.cu[j] == NOID ? DINF : nearest(M.lit.value[M.cu[j]] - q);
            }
            dump(out + "/res_rl.f64", a), dump(out + "/res_ru.f64", b), dump(out + "/res_cl.f64", c), dump(out + "/res_cu.f64", d);
        }
        if (A.has("y")) {
            Point y(M.lit, M.m());
            y.read(A.get("y"));
            std::vector<double> r(M.n());
            parallel_for(M.n(), lim.threads, 1 << 12, [&](size_t lo, size_t hi, int) {
                Acc acc;
                mpq_class q;
                for (size_t j = lo; j < hi; j++) acc.clear(), exact_dot(acc, M.A, u32(j), y), acc.get(q), r[j] = nearest(M.lit.value[M.cost[j]] - q);
            });
            dump(out + "/res_rc.f64", r);
        }
    } else if (A.cmd == "value") {
        if (A.has("x")) {
            Point x(M.lit, M.n());
            x.read(A.get("x"));
            PrimalValue v = primal_value(M, transpose(M.A, M.m()), x, lim.threads);
            J.exact("P", v.P, 1).num("violated_rows", v.bad_rows).num("violated_bounds", v.bad_cols).exact("eps", v.eps, 1);
        }
        if (A.has("y")) {
            Point y(M.lit, M.m());
            y.read(A.get("y"));
            DualValue v = dual_value(M, y, true, lim.threads);
            J.exact("D0", v.D, -1).num("sign_failures", v.bad_rows + v.bad_cols).num("worst_sign_failure", v.worst).exact("norm1", v.norm1, 1);
        }
    } else throw Rejected("unknown command " + A.cmd);
    J.sec("sec_work", now() - t0).num("peak_mb", peak_mb()).flag("ok", code == 0);
    if (A.has("json")) {
        FILE* f = fopen(A.get("json").c_str(), "w");
        if (!f || fputs((J.done() + "\n").c_str(), f) < 0 || fclose(f)) throw std::runtime_error("cannot write " + A.get("json"));
    } else puts(J.done().c_str());
    return code;
}

int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (Rejected& e) {
        fprintf(stderr, "excert_core: rejected: %s\n", e.what());
        return 2;
    } catch (std::exception& e) {
        fprintf(stderr, "excert_core: %s\n", e.what());
        return 3;
    }
}
