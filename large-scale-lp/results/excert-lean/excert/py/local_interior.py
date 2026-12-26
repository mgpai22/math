"""A second point with slack, close to one floating-point solution. Nothing here depends on a model.

K = { glo <= G z <= ghi, zlo <= z <= zhi } is the set of feasible prices or plans. The blend of excert_core needs a point of K with slack
in every constraint that can have slack. For a large LP, or for vectors of a solver that is not at hand, one more solve of the whole
LP is too expensive or not exact enough. This module solves a smaller problem. It takes the exact residuals of the point, equilibrates
G, measures in the unit u of the largest violation, and asks for a change d in the box |d| <= T that repairs all constraints:
glo - G z <= u G d <= ghi - G z. The data are of size 1 to T, so an error of 1e-8 of the solver is an error of 1e-8 u. An interior
point method without crossover and without cost ends in the relative interior of this set. Constraints that the box alone implies are
dropped."""
import importlib.util
import numpy as np
import scipy.sparse as sp

SOLVER = "hipo" if importlib.util.find_spec("highspy_extras") else "ipm"


def equilibrate(G):
    """powers of 2 for rows and columns that bring the entries close to 1"""
    R, C = np.ones(G.shape[0]), np.ones(G.shape[1]); B = np.abs(G.data); row = np.repeat(np.arange(G.shape[0], dtype=np.int32), np.diff(G.indptr))
    root = lambda v: np.sqrt(np.where(v > 0, v, 1.0))
    for _ in range(8):
        p, q = np.zeros(len(R)), np.zeros(len(C)); np.maximum.at(p, row, B); np.maximum.at(q, G.indices, B); p, q = root(p), root(q)
        B = B / (p[row] * q[G.indices]); R /= p; C /= q
    return 2.0 ** np.round(np.log2(R)), 2.0 ** np.round(np.log2(C))


def second_point(run, LP, lp, kind, z, freeze, eps=0.0, trust=100.0, face=1e-6, strict=1e-5, tol=1e-8):
    """kind: "dual" (z = prices) or "primal" (z = plan). `freeze`: slacks of the other side. An entry at a bound stays there if its
    slack is above `face`. returns (point inside its bounds, second point, width of the constraints), or None"""
    dual, INF, m, n = kind == "dual", np.inf, len(lp.rl), len(lp.c)
    zlo, zhi = (np.where(np.isfinite(lp.ru), -INF, 0.0), np.where(np.isfinite(lp.rl), INF, 0.0)) if dual else (lp.cl, lp.cu)
    z = np.clip(z, zlo, zhi); z.tofile(run.tmp / "near.f64"); np.zeros(len(z)).tofile(run.tmp / "near.tail.f64")
    run.core("residual", "--y" if dual else "--x", run.tmp / "near", "--out", run.tmp); res = lambda k: np.fromfile(run.tmp / f"res_{k}.f64")
    if dual: rc = res("rc"); lo, hi, G = np.where(np.isfinite(lp.cl), -INF, rc), np.where(np.isfinite(lp.cu), INF, rc), lp.A.T.tocsr()  # A_j'y <= c_j if u_j = inf, >= c_j if l_j = -inf
    else: lo, hi, G = res("rl"), res("ru"), lp.A.tocsr(); open_ = lp.rl != lp.ru; lo, hi = lo - eps * open_, hi + eps * open_
    R, C = equilibrate(G); G.data = G.data * np.repeat(R, np.diff(G.indptr)) * C[G.indices]; lo, hi = lo * R, hi * R
    worst = np.maximum(np.maximum(lo, -hi), 0); u = float(worst.max(initial=0))
    if u == 0 or not np.isfinite(u): return None
    dl, dh = np.maximum(-trust, (zlo - z) / (u * C)), np.minimum(trust, (zhi - z) / (u * C))
    still = (np.abs(freeze) > face) & ((z == zlo) | (z == zhi)); dl, dh = np.where(still, 0, dl), np.where(still, 0, dh)
    reach = abs(G) @ np.maximum(np.abs(dl), np.abs(dh)); small = lambda v: np.where(np.abs(v) < 1e-10, 0, v); lo, hi, dl, dh = (small(v) for v in (lo / u, hi / u, dl, dh))
    live = np.flatnonzero(((lo > -reach) | (hi < reach)) & (np.diff(G.indptr) > 0)); H = G[live].tocsc()
    lo, hi = np.where(lo[live] <= -reach[live], -INF, lo[live]), np.where(hi[live] >= reach[live], INF, hi[live])
    used = np.flatnonzero((np.diff(H.indptr) > 0) & (dl < dh)); H = H[:, used]; H.sort_indices()
    run.log(f"local {kind}: {int((worst > 0).sum())} violated, 1 unit = {u:.3g}, {H.shape[0]} rows, {H.shape[1]} columns, {H.nnz} entries, {int((lo == hi).sum())} equalities")
    _, v, *_ = run.solve(LP(H, np.zeros(len(used)), dl[used], dh[used], lo, hi), f"local interior {kind}", method=SOLVER, crossover="off", options=dict(ipm_optimality_tolerance=tol, primal_feasibility_tolerance=tol, dual_feasibility_tolerance=tol))
    if len(v) != len(used) or not np.isfinite(v).all(): return None
    out = z.copy(); out[used] += u * C[used] * np.clip(v, dl[used], dh[used]); return z, np.clip(out, zlo, zhi), strict * u / R


def local_lift(run, LP, lp, x, y, eps, dual, primal, good):
    """a second point for the prices and for the plan, and the exact blend of each pair"""
    rounds = {"blend-rounds": 12}; slack = lp.A @ x; slack = np.maximum(np.minimum(slack - lp.rl, lp.ru - slack), 0)
    q = second_point(run, LP, lp, "dual", y, slack)
    if q: dual("y3", "blend", y=run.put("ynear", q[0]), yint=run.put("yint", q[1]), width=run.put("wc", q[2]), near=0, **rounds)
    if good(): return
    q = second_point(run, LP, lp, "primal", x, lp.c - lp.A.T @ y, eps=float(eps))
    if q: primal("x3", "blend", x=q[0], xint=run.put("xint", q[1]), width=run.put("wr", q[2]), near="1e-9", centre=1, **rounds)
