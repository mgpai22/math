#!/usr/bin/env python3
"""excert: exact-decimal certificates for linear programs in MPS files. DESIGN.md describes the method.

  excert certify MODEL --out DIR [options]      certificate and result.json
  excert scan|info MODEL [options]              the exact scan or the parsed model, without a solver

Exit code of certify: 0 certificate, 1 no certificate or a weaker claim, 2 rejected input, 3 a verifier disagrees, 4 the Lean step failed.
"""
import argparse, hashlib, json, math, os, shutil, subprocess, sys, threading, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "py"))
CORE, VP, VD, LEAN = ROOT / "src/excert_core", ROOT / "verify/bin/verify_primal_mps", ROOT / "verify/bin/verify_dual_mps", ROOT / "py/excert_lean.py"
import excert_lean
from forced_lift import forced_plan
from local_interior import local_lift
INF = float("inf")
sys.set_int_max_str_digits(0)


class Stop(Exception):
    """a stage cannot continue; the message is the reason"""


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        while b := f.read(1 << 22): h.update(b)
    return h.hexdigest()


def dec(q, up, dp=18):
    """decimal with dp places, rounded up or down"""
    n = q.numerator * 10**dp
    v = -(-n // q.denominator) if up else n // q.denominator
    s = str(abs(v)).rjust(dp + 1, "0")
    return ("-" if v < 0 else "") + s[:-dp] + "." + s[-dp:]


def free_gb():
    for l in open("/proc/meminfo"):
        if l.startswith("MemAvailable"): return int(l.split()[1]) / 1e6
    return 0.0


# ---------------------------------------------------------------------------------------------- numeric LP and HiGHS
class LP:
    """min c'x + off, rl <= A x <= ru, cl <= x <= cu in binary64. A is a scipy CSC matrix."""
    def __init__(s, A, c, cl, cu, rl, ru, off=0.0): s.A, s.c, s.cl, s.cu, s.rl, s.ru, s.off = A, c, cl, cu, rl, ru, off

    @classmethod
    def load(cls, d, off):
        import scipy.sparse as sp
        r = lambda n, t=np.float64: np.fromfile(d / n, t)
        st, c, rl = r("start.i64", np.int64), r("c.f64"), r("rl.f64")
        A = sp.csc_matrix((r("value.f64"), r("index.u32", np.uint32).astype(np.int32 if len(st) and st[-1] < 2**31 else np.int64), st), shape=(len(rl), len(c)))
        return cls(A, c, r("cl.f64"), r("cu.f64"), rl, r("ru.f64"), off)


class Solver:
    """HiGHS through arrays. It never reads the MPS file."""
    def __init__(s, tol, limit, threads, log, tmp): s.tol, s.limit, s.threads, s.log, s.tmp, s.seconds, s.calls, s.basis = tol, limit, threads, log, tmp, 0.0, [], None

    def __call__(s, lp, what, method="choose", presolve="choose", start=None, crossover="on", options={}):
        """status, x, y, column status, row status. A process of its own does the solve, because HiGHS can ignore its time limit"""
        t = time.time(); f, g = s.tmp / "solve_in.npz", s.tmp / "solve_out.npz"; g.unlink(missing_ok=True); A = lp.A; opt = dict(output_flag=False, threads=s.threads, time_limit=s.limit, primal_feasibility_tolerance=s.tol, dual_feasibility_tolerance=s.tol, solver=method, presolve=presolve, run_crossover=crossover); opt.update(options)
        with open(f, "wb") as o: np.savez(o, c=lp.c, cl=lp.cl, cu=lp.cu, rl=lp.rl, ru=lp.ru, off=lp.off, start=A.indptr, index=A.indices, value=A.data, options=json.dumps(opt), **({} if start is None else dict(cs=start[0], rs=start[1])))
        p = subprocess.Popen([sys.executable, str(ROOT / "py/highs_child.py"), str(f), str(g)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, env=dict(os.environ, OPENBLAS_NUM_THREADS="1")); killed = False
        try: err = p.communicate(timeout=1.1 * s.limit + 30)[1]
        except subprocess.TimeoutExpired: p.kill(); err = p.communicate()[1]; killed = True
        except BaseException: p.kill(); p.wait(); raise
        f.unlink(); st, x, y, cs, rs = ("TimeLimit" if killed else "Crashed"), np.zeros(0), np.zeros(0), None, None
        if g.exists() and not killed and p.returncode == 0:
            with np.load(g) as z: st, x, y = str(z["st"]), z["x"], z["y"]; cs, rs = (z["cs"], z["rs"]) if "cs" in z else (None, None)
        if st == "Crashed" and err: s.log("HiGHS: " + err.strip().splitlines()[-1])
        s.basis = None if cs is None else (cs, rs)
        dt = time.time() - t; s.seconds += dt; s.calls.append(dict(what=what, status=st, seconds=round(dt, 3), tol=s.tol, killed=killed)); s.log(f"HiGHS {what}: {st} {dt:.2f}s" + (", killed: it ignored its time limit" if killed else ""))
        return st, x, y, cs, rs


def hstack(A, *B):
    import scipy.sparse as sp
    return sp.hstack([A, *[b for b in B if b.shape[1]]], format="csc")


def unit(m, rows, sign):
    import scipy.sparse as sp
    return sp.csc_matrix((np.full(len(rows), sign), (rows, np.arange(len(rows)))), shape=(m, len(rows)))


def interior(solve, lp, x, y, form, scale=1.0):
    """DESIGN.md 6.7: one LP whose optimum has slack in every row side and every reduced cost that can have slack.
    returns (plan, prices, row slack asked for, reduced cost slack asked for), or None"""
    A, c, cl, cu, rl, ru = lp.A, lp.c, lp.cl, lp.cu, lp.rl, lp.ru; m, n = A.shape
    big = abs(A).max(axis=0).toarray().ravel() if A.nnz else np.zeros(n)
    w = np.maximum(np.maximum(np.abs(c), big), 1e-6); lo, hi = np.isfinite(cl), np.isfinite(cu)
    one = np.where(lo & hi, 0.0, lo * 1.0 - hi * 1.0); ine = rl != ru
    dist = np.where(one > 0, x - np.where(lo, cl, 0), np.where(one < 0, np.where(hi, cu, 0) - x, 0))
    tgt = 1e-7 * max(1.0, abs(float(c @ x) + lp.off)); pick = lambda s: min(1e-3, max(1e-6, tgt / max(1e-30, float(s)))) * scale
    dl, et = pick((w * np.abs(dist)).sum()), pick(np.abs(y[ine]).sum())
    gap = np.where(ine, np.minimum(et, np.where(np.isfinite(ru - rl), ru - rl, INF) / 4), 0.0)
    c2, rl2, ru2 = c - dl * w * one, rl + gap, ru - gap
    if form == "plain":
        st, xi, yi, *_ = solve(LP(A, c2, cl, cu, rl2, ru2, lp.off), "interior plain")
        return (xi, yi, gap, dl * w) if st == "Optimal" else None
    # every margin can be given up at a price, so this LP is feasible and bounded whenever the model is
    X, Y = 100 * max(1.0, np.abs(x).max(initial=0)), 100 * max(1.0, np.abs(y).max(initial=0))
    lo2, hi2 = np.where(one < 0, cu - X, cl), np.where(one > 0, cl + X, cu); hd = np.flatnonzero(one)
    parts, cost, el, eu, own = [A[:, hd]], [c[hd]], [np.where(one[hd] > 0, 0, -INF)], [np.where(one[hd] > 0, INF, 0)], [hd]
    if form == "margin":
        op = cl < cu; e = np.minimum(et, np.where(lo & hi, cu - cl, INF) / 4)
        for side, idx in ((1, np.flatnonzero(op & lo)), (-1, np.flatnonzero(op & hi))):
            z = np.zeros(len(idx)); parts.append(A[:, idx]); cost.append(c[idx] - side * Y); own.append(idx)
            el.append(-e[idx] if side > 0 else z); eu.append(z if side > 0 else e[idx])
            if side > 0: lo2[idx] = cl[idx] + e[idx]
            else: hi2[idx] = cu[idx] - e[idx]
    k = sum(len(o) for o in own)
    for side, idx in ((1.0, np.flatnonzero((gap > 0) & np.isfinite(rl))), (-1.0, np.flatnonzero((gap > 0) & np.isfinite(ru)))):
        parts.append(unit(m, idx, side)); cost.append(np.full(len(idx), Y)); el.append(np.zeros(len(idx))); eu.append(gap[idx])
    st, xi, yi, *_ = solve(LP(hstack(A, *parts), np.concatenate([c2, *cost]), np.concatenate([lo2, *el]), np.concatenate([hi2, *eu]), rl2, ru2, lp.off), "interior " + form)
    if st != "Optimal": return None
    xs = xi[:n].copy(); np.add.at(xs, np.concatenate(own), xi[n:n + k]); return xs, yi, gap, dl * w


def elastic(solve, lp, rl, ru, cl, cu, dl):
    """min e: rows widened by e. dl > 0 asks for reduced cost margins on columns with an infinite side.
    returns status, step, e, ray (norm1 <= 1), margins"""
    import scipy.sparse as sp
    m, n = lp.A.shape; lo, hi = np.flatnonzero(np.isfinite(rl)), np.flatnonzero(np.isfinite(ru)); R = lp.A.tocsr()
    A = sp.vstack([R[lo], R[hi]], format="csc"); k = A.shape[0]
    L, U = np.concatenate([rl[lo], np.full(len(hi), -INF)]), np.concatenate([np.full(len(lo), INF), ru[hi]])
    e = sp.csc_matrix(np.concatenate([np.ones(len(lo)), -np.ones(len(hi))]).reshape(k, 1)); c = np.zeros(n); w = np.full(n, 1e-6)
    if lp.A.nnz: w = np.maximum(w, abs(lp.A).max(axis=0).toarray().ravel())
    a, b = cl.copy(), cu.copy(); fl, fu = np.isfinite(cl), np.isfinite(cu); up, dn = np.flatnonzero(fl & ~fu), np.flatnonzero(fu & ~fl); ex = []
    if dl:
        c[up], b[up], c[dn], a[dn] = -dl * w[up], cl[up] + 1, dl * w[dn], cu[dn] - 1; ex = [A[:, up], A[:, dn]]
    z = lambda q, v: np.full(len(q), v)
    if dl: C, lo2, hi2 = [z(up, 0.0), z(dn, 0.0)], [z(up, 0.0), z(dn, -INF)], [z(up, INF), z(dn, 0.0)]
    else: C = lo2 = hi2 = []
    st, x, y, *_ = solve(LP(hstack(A, e, *ex), np.concatenate([c, [1.0], *C]), np.concatenate([a, [0.0], *lo2]), np.concatenate([b, [INF], *hi2]), L, U), f"elastic margin {dl:g}")
    if st != "Optimal": return st, None, None, None, None
    q = np.zeros(m); np.add.at(q, lo, y[:len(lo)]); np.add.at(q, hi, y[len(lo):])
    return st, x[:n], float(x[n]), q, dl * w


# ---------------------------------------------------------------------------------------------- pipeline
class Run:
    def __init__(s, a):
        s.a, s.out, s.tmp, s.t0, s.stages = a, Path(a.out), Path(a.out) / "tmp", time.time(), []
        shutil.rmtree(s.tmp, ignore_errors=True); s.tmp.mkdir(parents=True)  # a parsed model of an earlier run must not survive
        s.res = dict(model=os.path.abspath(a.model), dialect=[], status="UNDECIDED"); s.lp = None
        for f in [f + e for f in ("x", "y", "ray", "d") for e in (".f64", ".tail.f64", ".delta")] + [VP.name + ".json", VD.name + ".json", "Certificate.lean", "lean.json", "lean.log", VP.name + ".log", VD.name + ".log"]: (s.out / f).unlink(missing_ok=True)

    def log(s, m):
        if not s.a.quiet: print(f"[{time.time() - s.t0:8.2f}s] {m}", file=sys.stderr, flush=True)

    def core(s, cmd, *opt, okay=(0,)):
        """one excert_core call. returns its JSON"""
        js = s.tmp / f"{len(s.stages):02d}_{cmd}.json"; dialect = [q for d in s.a.dialect for q in ("--dialect", d)]
        c = [str(CORE), cmd, s.a.model, "--json", str(js), "--threads", str(s.a.threads), "--cache", str(s.tmp / "model.bin"), *dialect, *map(str, opt)]
        for k in ("core_max", "bits_max", "fill_max", "seconds"):
            if getattr(s.a, k): c += ["--" + k.replace("_", "-"), str(getattr(s.a, k))]
        t = time.time(); p = subprocess.run(c, stderr=subprocess.PIPE, text=True); dt = time.time() - t
        s.stages.append(dict(stage=cmd, seconds=round(dt, 3), exit=p.returncode))
        if p.returncode not in okay: raise Stop(p.stderr.strip() or f"excert_core {cmd}: exit {p.returncode}")
        r = json.loads(js.read_text()); s.stages[-1]["peak_mb"] = round(r["peak_mb"]); 
        for q in r.get("attempts", []): s.log(f"  {cmd} {q['how']}: " + (q.get("fail") or "ok") + f"  t={q['t']:.1e} core={q.get('core', 0)} {q['seconds']}s")
        return r

    def put(s, name, v): p = s.tmp / (name + ".f64"); np.asarray(v, "<f8").tofile(p); return p
    def stem(s, name): return s.out / name

    def arrays(s):
        if s.lp is None:
            r = s.core("export", "--out", s.tmp); s.lp = LP.load(s.tmp, r["offset"])
            for f in ("start.i64", "index.u32", "value.f64", "c.f64", "cl.f64", "cu.f64", "rl.f64", "ru.f64"): (s.tmp / f).unlink()
        return s.lp

    def guard(s):
        m, n, z = s.info["m"], s.info["n"], s.info["nonzeros_A"]; need = (450 * (m + n) + 150 * z) / 1e9; have = s.a.mem_gb or 0.8 * free_gb()
        if need > have: raise Stop(f"HiGHS needs about {need:.1f} GB for this model and the guard allows {have:.1f} GB. Use --external-x and --external-y")

    # ---- lifts. Each returns the core JSON and keeps the witness under a name of its own
    def lift(s, kind, name, modes, okay=(0, 1), **files):
        opt = ["--out", s.tmp, "--name", name, "--modes", modes]
        for k, v in files.items():
            if v is not None: opt += ["--" + k, v]
        r = s.core("lift-" + kind, *opt, okay=okay); r["name"] = name; return r

    def keep(s, name, final):
        for e in (".f64", ".tail.f64", ".delta"):
            (s.out / (final + e)).unlink(missing_ok=True)
            if (s.tmp / (name + e)).exists(): shutil.move(s.tmp / (name + e), s.out / (final + e))

    def optimal(s, x, y, basis, mid):
        """exact plan and exact prices from floating-point vectors"""
        eps = F(s.a.eps) if s.a.eps not in ("auto", None) else F(0); E = f"{eps.numerator}/{eps.denominator}"
        fx, fy = s.put("xhat", x) if x is not None else None, s.put("yhat", y) if y is not None else None
        cs = rs = None
        if basis: cs, rs = s.tmp / "cs.i1", s.tmp / "rs.i1"; basis[0].astype(np.int8).tofile(cs), basis[1].astype(np.int8).tofile(rs)
        if s.a.lift == "blend": basis = None
        better = lambda new, old, key, up: new is not None and new["ok"] and (old is None or not old["ok"] or (F(new[key]) < F(old[key]) if up else F(new[key]) > F(old[key])))
        gap = lambda: s.gap(P, D, eps) if P and D and P["ok"] and D["ok"] else INF
        infeasible = lambda q: q and q["status"] == "farkas" and q.get("ray", {}).get("proves_infeasible")
        st = dict(colstat=cs, rowstat=rs); D = P = None
        def dual(name, modes, y=fy, **k):
            nonlocal D
            q = s.lift("dual", name, modes, y=y, **k); D = q if D is None or better(q, D, "D0", False) else D; return q
        def primal(name, modes, x=None, **k):
            nonlocal P
            q = s.lift("primal", name, modes, x=fx if x is None else s.put("xother", x), eps=E, **k); P = q if P is None or better(q, P, "P", True) or infeasible(q) else P; return q
        if fy: dual("y0", "as_is")
        if fx: primal("x0", "as_is")
        if basis and gap() != 0:  # the exact vertex of the basis, without any repair
            if fy: dual("y0v", "vertex", rounds=1, releases=0, **st)
            if fx: primal("x0v", "vertex", rounds=1, releases=0, **st)
            if fx and fy and gap() != 0 and s.a.solver == "highs" and not eps: s.refine(x, y, basis, dual, primal, gap)
        if s.a.lift != "blend":  # tight rows with repair
            for m in (("vertex", "snap", "tight") if basis else ("snap", "tight")):
                if m == "tight" and s.a.local_interior == "on": continue  # its repair rounds can take longer than the local problem
                k = st if m == "vertex" else {}
                if fy and not D["ok"]: dual("y0r", m, **k)
                if fx and not P["ok"] and not infeasible(P): primal("x0r", m, **k)
        if infeasible(P): return P, D, eps
        target = s.a.target_ppm if s.a.target_ppm is not None else 0.01 if s.info["nonzeros_A"] < 200000 else 1.0  # better than this is not worth an LP solve
        for k, m in enumerate(mid or []):  # interior points from outside
            if gap() <= target: break
            xi, yi = m
            if yi is not None: dual(f"y1{k}", "blend", yint=s.put("yint", yi))
            if xi is not None: primal(f"x1{k}", "blend", xint=s.put("xint", xi))
        if gap() > target and s.a.lift != "blend" and D and P:  # a vertex near the point can be better than the point
            if D["ok"] and D["status"] == "blend": dual("y0t", "tight")
            if P["ok"] and P["status"] == "blend" and gap() > target: primal("x0t", "tight")
        if gap() > target and s.a.solver == "highs" and x is not None and y is not None:
            lp = s.arrays(); s.guard(); i = 0; good = lambda: gap() <= target; fits = lambda k: getattr(s.a, k) != "off" and not good(); order = (1.0, 1e-2)
            if eps: lp = LP(lp.A, lp.c, lp.cl, lp.cu, lp.rl - float(eps), lp.ru + float(eps), lp.off)
            # no plan and huge prices: the interior LPs price a violated row by max|y| and cannot work. Fix the forced columns first
            early = P and not P["ok"] and np.abs(y).max(initial=0) > 1e6 * max(1.0, np.abs(lp.c).max(initial=0))
            if fits("forced_lift") and (early or s.a.forced_lift == "on"): forced_plan(s, lp, LP, interior, primal, good)
            if fits("local_interior") and s.a.local_interior == "on": local_lift(s, LP, lp, x, y, eps, dual, primal, good); order = ()
            for scale in order:
                for form in ("plain", "capped", "margin"):
                    if gap() <= target: break
                    if form == "margin" and P and P["ok"] and max(a["t"] for a in P["attempts"]) <= 1e-3 and gap() <= 1: continue
                    if s.solve.calls and s.solve.calls[-1]["status"] in ("TimeLimit", "Crashed") and s.solve.calls[-1]["what"].startswith("interior"): break  # the next form would end the same way
                    r = interior(s.solve, lp, x, y, form, scale)
                    if r is None: continue
                    xi, yi, wr, wc = r; i += 1
                    if not (D and D["ok"] and D["status"] != "blend") or gap() > target: dual(f"y2{i}", "blend", yint=s.put("yint", yi), width=s.put("wc", wc))
                    if gap() <= target: break
                    if infeasible(primal(f"x2{i}", "blend", xint=s.put("xint", xi), width=s.put("wr", wr))): return P, D, eps
            # last resorts
            if fits("forced_lift") and not early and s.a.forced_lift != "on" and not (P and P["ok"]): forced_plan(s, lp, LP, interior, primal, good)
            if fits("local_interior") and s.a.local_interior != "on": local_lift(s, LP, lp, x, y, eps, dual, primal, good)
        return P, D, eps

    def refine(s, x, y, basis, dual, primal, gap):
        """the basis is optimal within the solver tolerance but not exactly. Solve the LP of the exact residuals in growing units from this
        basis (Gleixner, Steffy, Wolter) and test each new basis in exact arithmetic"""
        try: lp = s.arrays(); s.guard()
        except Stop as e: s.log(str(e)); return
        add = lambda c, st: (lambda a: (lambda h, t: (h, t - (h - a)))(a + ((c[0] - (a - (a - c[0]))) + (st - (a - c[0])) + c[1]), (c[0] - (a - (a - c[0]))) + (st - (a - c[0])) + c[1]))(c[0] + st)
        n, m = len(x), len(y); X, Y = (np.clip(x, lp.cl, lp.cu), np.zeros(n)), (np.where(((y > 0) & ~np.isfinite(lp.rl)) | ((y < 0) & ~np.isfinite(lp.ru)), 0.0, y), np.zeros(m)); start = s.solve.basis
        if start is None or len(start[0]) != n: start = basis
        r, top = 0, 24
        while r < 5:
            r += 1
            for name, v in (("X", X), ("Y", Y)): v[0].tofile(s.tmp / f"{name}.f64"), v[1].tofile(s.tmp / f"{name}.tail.f64")
            s.core("residual", "--x", s.tmp / "X", "--y", s.tmp / "Y", "--out", s.tmp); rl, ru, cl, cu, d = (np.fromfile(s.tmp / f"res_{k}.f64") for k in ("rl", "ru", "cl", "cu", "rc"))
            vp = max(0.0, rl.max(initial=0), -ru.min(initial=0), cl.max(initial=0), -cu.min(initial=0)); vd = max(0.0, d[~np.isfinite(lp.cl)].max(initial=0), -d[~np.isfinite(lp.cu)].min(initial=0)); u = lambda v: 2.0 ** min(top * r, 60 if v == 0 else -math.ceil(math.log2(v)))
            Sp, Sd = u(vp), u(vd)
            with np.errstate(over="ignore", invalid="ignore"): q = [np.where(np.abs(v * Sp) >= 1e19, np.sign(v) * INF, v * Sp) for v in (cl, cu, rl, ru)]
            st, dx, dy, cs, rs = s.solve(LP(lp.A, d * Sd, *q), f"refinement {r}, units 2^{int(math.log2(Sp))} and 2^{int(math.log2(Sd))}", start=start)
            if st != "Optimal" or cs is None:  # scaled data out of the range of the solver: once more in smaller units
                if top == 24 and r == 1: r, top = 0, 10; continue
                break
            start = s.solve.basis; X, Y = add(X, dx / Sp), add(Y, dy / Sd); cs.astype(np.int8).tofile(s.tmp / "cs.i1"), rs.astype(np.int8).tofile(s.tmp / "rs.i1"); f = dict(colstat=s.tmp / "cs.i1", rowstat=s.tmp / "rs.i1", rounds=1, releases=0)
            dual(f"yv{r}", "vertex", **f); primal(f"xv{r}", "vertex", **f)
            if gap() == 0: break

    @staticmethod
    def denominator(P, D): return D if D > 0 else -P if P < 0 else F(1)
    def gap(s, P, D, eps):
        p, d = F(P["P"]), F(D["D0"]) - eps * F(D["norm1"]); return float((p - d) / s.denominator(p, d)) * 1e6

    def rays(s, x):
        """Farkas ray from elastic LPs in growing units. returns the best exact ray"""
        lp = s.arrays(); m, n = lp.A.shape; best = None; x = np.zeros(n) if x is None or len(x) != n else x
        cur = [np.clip(x, lp.cl, lp.cu), np.zeros(n)]; plan = None
        for rnd in range(6):
            cur[0].tofile(s.tmp / "cur.f64"), cur[1].tofile(s.tmp / "cur.tail.f64"); v = s.core("value", "--x", s.tmp / "cur"); eps = F(v["eps"])
            if v["violated_bounds"] == 0 and (plan is None or eps < plan):
                plan = eps
                for e in (".f64", ".tail.f64"): shutil.copy(s.tmp / ("cur" + e), s.tmp / ("plan" + e))
            if rnd == 0: S, r = 1.0, (lp.rl, lp.ru, lp.cl, lp.cu); base = [np.zeros(n), np.zeros(n)]
            else:
                if eps == 0: break
                s.core("residual", "--x", s.tmp / "cur", "--out", s.tmp); S = 2.0 ** (13 - math.ceil(math.log2(eps))); base = cur
                with np.errstate(over="ignore", invalid="ignore"): r = [np.fromfile(s.tmp / f"res_{k}.f64") * S for k in ("rl", "ru", "cl", "cu")]
                r = [np.where(np.abs(q) >= 1e15, np.sign(q) * INF, q) for q in r]
            st, d, t, y, _ = elastic(s.solve, lp, *r, 0.0)
            if st != "Optimal": break
            step = d / S; a = base[0] + step; bb = a - base[0]; tail = (base[0] - (a - bb)) + (step - bb) + base[1]; h = a + tail; cur = [h, tail - (h - a)]
            for k, (lo, hi) in enumerate(((lp.cl, lp.cu),)): out = (cur[0] < lo) | (cur[0] > hi); cur[0] = np.clip(cur[0], lo, hi); cur[1][out] = 0
            if t > 1e-6:
                fy = s.put("rayhat", y)
                q = s.lift("farkas", f"r{rnd}", "as_is,tight", y=fy); best = s.best_ray(best, q)
                for dl in () if best else (1e-4, 1e-6, 1e-8):
                    st, _, _, yi, wd = elastic(s.solve, lp, *r, dl)
                    if st == "Optimal": q = s.lift("farkas", f"r{rnd}_{dl:g}", "blend", y=fy, yint=s.put("rayint", yi), width=s.put("wd", wd)); best = s.best_ray(best, q)
                    if best: break
            if best and (t / S) < float(F(best["eps_lo"])) * (1 + 1e-6): break
        return best, plan

    @staticmethod
    def best_ray(a, b): return b if b.get("proves_infeasible") and (a is None or F(b["eps_lo"]) > F(a["eps_lo"])) else a

    def unbounded(s):
        """recession direction with negative cost, and a plan"""
        lp = s.arrays(); A, c = lp.A, lp.c; m, n = A.shape; z = lambda v: np.where(np.isfinite(v), 0.0, v)
        rl, ru, cl, cu = z(lp.rl), z(lp.ru), np.maximum(z(lp.cl), -1), np.minimum(z(lp.cu), 1)
        st, d, *_ = s.solve(LP(A, c, cl, cu, rl, ru), "recession cone")
        if st != "Optimal" or c @ d >= 0: return None
        fd = s.put("dhat", d); q = s.lift("unbounded", "d0", "as_is,tight", x=fd)
        if not q["ok"]:
            gap = np.where(rl != ru, 1e-3, 0.0); Y = 10 * (1 + np.abs(c).max() / max(1e-3, abs(c @ d))); lo, hi = np.flatnonzero((gap > 0) & np.isfinite(rl)), np.flatnonzero((gap > 0) & np.isfinite(ru))
            B = hstack(A, unit(m, lo, 1.0), unit(m, hi, -1.0)); k = len(lo) + len(hi)
            st, di, *_ = s.solve(LP(B, np.concatenate([c, np.full(k, Y)]), np.concatenate([cl, np.zeros(k)]), np.concatenate([cu, gap[lo], gap[hi]]), rl + gap, ru - gap), "recession cone interior")
            if st == "Optimal": q = s.lift("unbounded", "d1", "blend", x=fd, xint=s.put("dint", di[:n]), width=s.put("wr", gap))
        return q if q["ok"] else None

    def feasible(s, eps):
        """exact plan of the model without its cost"""
        lp = s.arrays(); q = LP(lp.A, np.zeros(len(lp.c)), lp.cl, lp.cu, lp.rl, lp.ru); st, x, y, cs, rs = s.solve(q, "plan")
        if st != "Optimal": return None
        fx = s.put("xhat", x); st = {}
        if cs is not None: st = dict(colstat=s.tmp / "cs.i1", rowstat=s.tmp / "rs.i1"); cs.tofile(st["colstat"]), rs.tofile(st["rowstat"])      # an interior solution has no basis
        P = s.lift("primal", "f0", "as_is,vertex,tight", x=fx, eps=eps, **st)
        for form in ("plain", "capped", "margin"):
            if P["ok"]: break
            r = interior(s.solve, q, x, y, form)
            if r: P = s.lift("primal", "f1", "blend", x=fx, xint=s.put("xint", r[0]), width=s.put("wr", r[2]), eps=eps)
        return P

    # ---- independent checks
    def verify(s, prog, *opt):
        """one verifier run. returns its JSON; a missing program is reported, a failed check is an error of the lifter. The program writes its
        canonical dump into a pipe, so the digest needs no disk space. All programs must read the same bytes and the same LP"""
        if not prog.exists(): s.res["verified"] = False; s.res.setdefault("notes", []).append(f"{prog.name} is not built: the claims rest on the lifter only"); return None
        js = s.out / (prog.name + ".json"); t = time.time(); dump = hashlib.sha256(); out, to = os.pipe()
        def drain():
            with open(out, "rb") as f:
                while b := f.read(1 << 20): dump.update(b)
        reader = threading.Thread(target=drain); reader.start()
        try: p = subprocess.run([str(prog), *map(str, opt), *[q for d in s.vdialect for q in ("--dialect", d)], "--json", str(js), "--threads", str(s.a.threads), "--dump", f"/dev/fd/{to}"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, pass_fds=(to,))
        finally: os.close(to); reader.join()
        (s.out / (prog.name + ".log")).write_text(p.stdout); s.stages.append(dict(stage=prog.name, seconds=round(time.time() - t, 3), exit=p.returncode)); s.log(f"{prog.name}: exit {p.returncode}")
        if p.returncode: raise RuntimeError(f"{prog.name} disagrees with the lifter (exit {p.returncode}): {p.stdout.strip()[-600:]}")
        s.res.setdefault("verified", True); r = json.loads(js.read_text()); m = r["model"]; s.res.setdefault("verdicts", {})[prog.name] = r["status"]
        if m["fingerprint"] != s.info["fingerprint"]: raise RuntimeError(f"{prog.name} reads another model: fingerprint {m['fingerprint']}, lifter {s.info['fingerprint']}")
        s.res.setdefault("fingerprints", {})[prog.name] = m["fingerprint"]; read = s.res.setdefault("readings", {}); read[prog.name] = dict(model_sha256=m["sha256"], canonical_dump_sha256=dump.hexdigest())
        if any(q != read[prog.name] for q in read.values()): raise RuntimeError(f"the verifiers read different models: {read}")
        return r

    def second_reader(s):
        """some claims need one program only. The other one still has to accept the file and to find the same LP"""
        for p in (VP, VD):
            if s.res.get("verified") and p.name not in s.res["readings"]: s.verify(p, s.a.model, "--parse-only")

    def certify(s):
        a = s.a; r = s.res; s.solve = Solver(a.tol, a.time_limit, a.solver_threads, s.log, s.tmp)
        s.info = s.core("info"); r["fingerprint"] = s.info["fingerprint"]
        for k in ("m", "n", "nonzeros_A", "sense", "format", "counts", "notes"): r[k] = s.info[k]
        r["dialect"] = s.info["dialect"]; s.vdialect = [("format=" + s.info["format"]) if d.startswith("format=") else d for d in s.info["dialect"].split(",")]; r["dialect"] = ",".join(s.vdialect)
        user = F(a.eps) if a.eps != "auto" else None
        if not a.no_scan:
            q = s.core("scan", "--out", s.tmp, "--name", "scanray"); r["scan"] = {k: q[k] for k in ("contradictions", "kinds", "findings", "result", "parallel_groups")}
            if q["result"] == "INFEASIBLE_BOUNDS":
                r.update(status="CERTIFIED_INFEASIBLE", kind="INFEASIBLE_BOUNDS", eps_min=None); s.verify(VD, a.model, "--empty-box"); return
            if q["result"] == "INFEASIBLE" and (user is None or user < F(q["findings"][0]["eps_min"])): return s.infeasible(dict(q["ray"], name="scanray"), None)
        x = y = basis = None; mid = []
        if a.external_x or a.external_y:
            vec = lambda p, k: None if not p else s.vector(p, k)
            x, y = vec(a.external_x, r["n"]), vec(a.external_y, r["m"]); st = "Optimal"
            if a.external_xint or a.external_yint: mid = [(vec(a.external_xint, r["n"]), vec(a.external_yint, r["m"]))]
            if a.external_basis: basis = [np.fromfile(a.external_basis + e, np.int8) for e in ("_cbasis.i1", "_rbasis.i1")]
        elif a.solver == "external": raise Stop("--solver external needs --external-x and --external-y")
        else:
            s.guard(); st, x, y, cs, rs = s.solve(s.arrays(), "model", method=a.method, crossover="off" if a.no_crossover else "on")
            if st in ("UnboundedOrInfeasible",): st, x, y, cs, rs = s.solve(s.arrays(), "model without presolve", presolve="off")
            if cs is not None: basis = (cs, rs)
            if a.save_solution and st == "Optimal":
                for e, v in (("_x.f64", x), ("_y.f64", y), ("_cbasis.i1", cs), ("_rbasis.i1", rs)):
                    if v is not None: v.tofile(a.save_solution + e)
        r["solver_status"] = st
        if st == "Unbounded":
            d = s.unbounded(); P = s.feasible("0") if d else None
            if d and P and P["ok"]:
                s.keep(d["name"], "d"), s.keep(P["name"], "x"); r.update(status="CERTIFIED_UNBOUNDED", ray_cost=d["ray_cost"], ray_cost_dec=d["ray_cost_dec"], P=P["P"]); s.verify(VP, a.model, s.stem("x.f64"), "--unbounded", s.stem("d.f64")); return
            if d: s.keep(d["name"], "d"); r.update(status="DUAL_INFEASIBLE", ray_cost=d["ray_cost"]); s.verify(VP, a.model, "--ray-only", s.stem("d.f64")); return
            raise Stop("no exact ray")
        some = lambda v, n: v is not None and len(v) == n and np.isfinite(v).all() and np.any(v)
        if st == "Optimal" or (st in ("Unknown", "TimeLimit", "IterationLimit") and some(x, r["n"]) and some(y, r["m"])):  # the status proves nothing, the vectors may
            P, D, eps = s.optimal(x, y, basis, mid)
            if P and P["status"] == "farkas" and P.get("ray", {}).get("proves_infeasible"): return s.infeasible(dict(P["ray"], name="ray"), None)
            if P and D and P["ok"] and D["ok"]: return s.interval(P, D, eps)
            if D and D["ok"] and P and user is None:  # no exact plan: is the model infeasible below the solver tolerance?
                if a.solver == "highs" and not a.external_x:
                    ray, plan = s.rays(x)
                    if ray: return s.infeasible(ray, plan)
                return s.interval(P, D, F(P["eps"]))
            if D and D["ok"]: s.keep(D["name"], "y"); r.update(status="DUAL_ONLY", D0=D["D0"], norm1=D["norm1"]); s.verify(VD, a.model, s.stem("y.f64")); return
            if P: e = P["eps"]; s.keep(P["name"], "x"); r.update(status="PRIMAL_ONLY", P=P["P"], eps=e); s.verify(VP, a.model, s.stem("x.f64"), "--eps", e); return
            raise Stop("no lift succeeded")
        if st in ("Infeasible", "UnboundedOrInfeasible", "Unknown", "TimeLimit", "IterationLimit", "SolveError"):
            ray, plan = s.rays(x)
            if ray: return s.infeasible(ray, plan)
        raise Stop(f"solver status {st}, and no exact ray")

    def vector(s, p, n):
        v = np.fromfile(p, "<f8")
        if len(v) != n: raise Stop(f"{p} holds {len(v)} doubles, the model needs {n}")
        if not np.isfinite(v).all(): raise Stop(f"{p} holds values that are not finite")
        return v

    def infeasible(s, ray, plan):
        s.keep(ray["name"], "ray"); r = s.res; r.update(status="CERTIFIED_INFEASIBLE", farkas_value=ray["farkas_value"], norm1=ray["norm1"], eps_lo=ray["eps_lo"], eps_lo_dec=ray["eps_lo_dec"])
        if plan is not None: r.update(eps_hi=str(plan), eps_hi_dec=dec(plan, True, 30))
        v = s.verify(VD, s.a.model, s.stem("ray.f64"), "--farkas", "--expect", "eps_min=" + ray["eps_lo"])
        return v

    def interval(s, P, D, eps):
        r = s.res; s.keep(P["name"], "x"), s.keep(D["name"], "y"); p, d0, l1 = F(P["P"]), F(D["D0"]), F(D["norm1"]); d = d0 - eps * l1; N = s.denominator(p, d); g = (p - d) / N
        assert p >= d, "weak duality fails"
        sg = -1 if r["sense"] == "max" else 1; lo, hi = (d, p) if sg > 0 else (-p, -d)
        r.update(status="CERTIFIED_INTERVAL" if g * 10**6 >= 1 else "CERTIFIED_OPTIMAL" if eps == 0 else "CERTIFIED_EPS", eps=str(eps), eps_dec=dec(eps, True, 30), P=str(p), D0=str(d0), norm1=str(l1), D_eps=str(d), P_dec=dec(p, True), D_eps_dec=dec(d, False), interval=[dec(lo, False), dec(hi, True)],
                 gap_ppm=float(g) * 1e6, gap_ppm_dec=dec(g * 10**6, True), below_1ppm=g * 10**6 < 1, exact_optimum=p == d, how=dict(primal=s.how(P), dual=s.how(D)))
        e = f"{eps.numerator}/{eps.denominator}"
        s.verify(VP, s.a.model, s.stem("x.f64"), "--eps", e, "--expect", s.expect("P", p)); s.verify(VD, s.a.model, s.stem("y.f64"), "--eps", e, "--expect", s.expect("D0", d0))

    def expect(s, k, q):
        t = str(q)
        if len(t) < 100000: return f"{k}={t}"
        p = s.tmp / f"expect_{k}"; p.write_text(t); return f"{k}=@{p}"

    @staticmethod
    def how(q):
        a = q["attempts"][-1]; keys = ("how", "t", "equalities", "peeled", "core", "dependent", "largest_block", "digits", "promoted", "released", "rounds", "move")
        return {**{k: a[k] for k in keys if k in a}, "rational_entries": q.get("rational_entries"), "max_denominator_bits": q.get("max_denominator_bits"), "seconds": round(sum(v["seconds"] for v in q["attempts"]), 3)}

    def lean(s):
        """the Lean certificate. returns False if a step that was asked for, or that ran, failed"""
        r = s.res; both = ("--primal-json", VP), ("--dual-json", VD); kind = r.get("kind") or r["status"]
        use = dict(CERTIFIED_OPTIMAL=both, CERTIFIED_EPS=both, CERTIFIED_INTERVAL=both, CERTIFIED_UNBOUNDED=both[:1], CERTIFIED_INFEASIBLE=both[1:]).get(kind)
        if s.a.lean == "off": r["lean"] = "off"; return True
        why = "excert_lean.py is missing" if not LEAN.exists() else "no verified claim" if not r.get("verified") else f"no Lean mode for {kind}" if not use else "no lean program" if not excert_lean.LEAN else None
        if why: r["lean"] = "not run: " + why; return s.a.lean == "auto"
        t = time.time(); j = [q for k, p in use for q in (k, str(s.out / (p.name + ".json")))]
        p = subprocess.run([sys.executable, str(LEAN), "--out", str(s.out / "Certificate.lean"), *j, "--lean", s.a.lean, "--result", str(s.out / "lean.json")], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (s.out / "lean.log").write_text(p.stdout); s.stages.append(dict(stage="lean", seconds=round(time.time() - t, 3), exit=p.returncode)); s.log(f"lean: exit {p.returncode}")
        r["lean"] = "proved" if p.returncode == 0 else f"exit {p.returncode}: " + p.stdout.strip()[-300:]; return p.returncode == 0

    def finish(s, code):
        r = s.res; r["stages"], r["solver_calls"] = s.stages, getattr(s, "solve", None) and s.solve.calls; r["seconds"] = round(time.time() - s.t0, 3); r["seconds_solver"] = round(s.solve.seconds, 3) if getattr(s, "solve", None) else 0
        r["files"] = {p.name: sha256(p) for p in sorted(s.out.iterdir()) if p.is_file() and p.name.split(".")[0] in ("x", "y", "ray", "d")}
        r["tools"] = {os.path.relpath(p, ROOT): sha256(p) for p in (CORE, VP, VD, Path(__file__).resolve()) if p.exists()}
        try: r["model_sha256"] = sha256(s.a.model) if os.path.isfile(s.a.model) else None
        except OSError: r["model_sha256"] = None      # the reason of the rejection is in the result
        (s.out / "result.json").write_text(json.dumps(r, indent=1) + "\n")
        if not s.a.keep: shutil.rmtree(s.tmp, ignore_errors=True)
        return code


GOOD = ("CERTIFIED_OPTIMAL", "CERTIFIED_EPS", "CERTIFIED_INFEASIBLE", "CERTIFIED_UNBOUNDED", "DUAL_INFEASIBLE")


def main(argv=None):
    p = argparse.ArgumentParser(prog="excert", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); sub = p.add_subparsers(dest="cmd", required=True)
    for name in ("certify", "scan", "info"):
        q = sub.add_parser(name); q.add_argument("model"); q.add_argument("--dialect", action="append", default=[], metavar="KEY=VALUE", help="reading of ambiguous MPS records, DESIGN.md 5.4"); q.add_argument("--threads", type=int, default=1)
        q.add_argument("--out", default="excert_out" if name == "certify" else None)
    q = sub.choices["certify"]
    q.add_argument("--solver", choices=("highs", "external"), default="highs"); q.add_argument("--solver-threads", type=int, default=1); q.add_argument("--tol", type=float, default=1e-9); q.add_argument("--time-limit", type=float, default=3600.0)
    q.add_argument("--external-x", metavar="F64"); q.add_argument("--external-y", metavar="F64", help="raw binary64 in file order, minimisation form, y_i > 0 prices the lower side"); q.add_argument("--external-xint"); q.add_argument("--external-yint", help="second point with slack")
    q.add_argument("--external-basis", metavar="PREFIX", help="PREFIX_cbasis.i1 and PREFIX_rbasis.i1: int8, 0 lower, 1 basic, 2 upper, 3 zero, 4 nonbasic")
    q.add_argument("--method", choices=("choose", "simplex", "ipm", "pdlp"), default="choose", help="HiGHS solver of the first solve"); q.add_argument("--no-crossover", action="store_true", help="interior solution without a basis")
    q.add_argument("--save-solution", metavar="PREFIX", help="write the solver's vectors in the format of --external-x, --external-y, --external-basis")
    q.add_argument("--eps", default="auto", help="row widening: auto, or a rational number"); q.add_argument("--target-ppm", type=float, help="stop to improve below this gap. default 0.01, and 1 from 200000 nonzeros on")
    q.add_argument("--lean", choices=("auto", "full", "infeasible", "unbounded", "endpoints", "off"), default="auto"); q.add_argument("--mem-gb", type=float); q.add_argument("--core-max", type=int); q.add_argument("--bits-max", type=int); q.add_argument("--fill-max", type=int); q.add_argument("--seconds", type=float, help="limit of one elimination")
    for o, h in (("--forced-lift", "fix the columns that rows force to a bound, then look for a plan"), ("--local-interior", "second point near the given vectors, from a small feasibility problem")):
        q.add_argument(o, choices=("auto", "on", "off"), default="auto", help=h + ". auto: if the other stages miss the target. on: right after the direct stages")
    q.add_argument("--lift", choices=("auto", "blend"), default="auto", help="blend: no vertex, only the point as it is and the blend with an interior point"); q.add_argument("--no-scan", action="store_true"); q.add_argument("--keep", action="store_true", help="keep temporary files"); q.add_argument("--quiet", action="store_true")
    a = p.parse_args(argv)
    if a.cmd != "certify":
        c = [str(CORE), a.cmd, a.model, "--threads", str(a.threads), *[q for d in a.dialect for q in ("--dialect", d)]]; return subprocess.run(c + (["--out", a.out] if a.out else [])).returncode
    s = Run(a); code = 0
    try:
        s.certify(); s.second_reader(); proved = s.lean()
        code = 1 if s.res["status"] not in GOOD or not s.res.get("verified") else 0 if proved else 4
    except Stop as e: s.res["reason"] = str(e); s.res["status"] = "REJECTED" if "rejected:" in str(e) else s.res["status"]; code = 2 if s.res["status"] == "REJECTED" else 1
    except RuntimeError as e: s.res.update(claimed=s.res["status"], status="VERIFIER_DISAGREES", verified=False, reason=str(e)); code = 3
    s.finish(code); r = s.res
    print(json.dumps({k: r[k] for k in ("status", "reason", "gap_ppm", "below_1ppm", "eps", "eps_lo_dec", "interval", "ray_cost_dec", "verified", "lean", "seconds") if k in r})); return code


if __name__ == "__main__": sys.exit(main())
