"""Plans for LPs whose prices are too large for the interior LPs of excert_cli.py. Nothing here depends on a model.

A row whose least activity equals its upper side forces every column in it to a bound, and the same holds for the largest activity
and the lower side. Chains of such rows give prices that grow exponentially, and floating-point solvers fail on them. `forced` finds
these columns by a fixpoint. `forced_plan` fixes them, drops the rows that hold only fixed columns, solves the rest, and lifts the
plan on the ORIGINAL model. The fixpoint and the solves are floating point and prove nothing. The lift and both verifiers use the
decimal text."""
import numpy as np


def forced(lp, tol=1e-12):
    """returns new column bounds, the rows that hold only fixed columns, and the number of columns that rows fix"""
    A = lp.A.tocsr(); m = A.shape[0]; cl, cu = lp.cl.copy(), lp.cu.copy()
    row, j, v = np.repeat(np.arange(m), np.diff(A.indptr)), A.indices, A.data
    size = lambda b: np.bincount(row, np.where(np.isfinite(b), np.abs(b), 0), m) + 1
    while True:
        free = cl[j] < cu[j]
        with np.errstate(invalid="ignore"):
            lo, hi = np.where(v > 0, v * cl[j], v * cu[j]), np.where(v > 0, v * cu[j], v * cl[j])
            least, most = np.bincount(row, lo, m), np.bincount(row, hi, m); live = np.bincount(row, free, m) > 0
            low = live & np.isfinite(least) & (least >= lp.ru - tol * size(lo))
            high = live & ~low & np.isfinite(most) & (most <= lp.rl + tol * size(hi))
        if not (low.any() or high.any()): break
        for rows, at_least in ((low, True), (high, False)):
            k = np.flatnonzero(rows[row] & (cl[j] < cu[j])); q = j[k]
            cl[q] = cu[q] = np.where((v[k] > 0) == at_least, cl[q], cu[q])
    return cl, cu, np.bincount(row, cl[j] < cu[j], m) == 0, int(((cl == cu) & (lp.cl < lp.cu)).sum())


def forced_plan(run, lp, LP, interior, primal, good):
    """tries plans of the reduced LP. `primal(name, modes, x, **options)` lifts on the original model, `good()` says when to stop"""
    cl, cu, dead, fixed = forced(lp)
    run.log(f"forced columns {fixed} of {len(cl)}, rows without a free column {int(dead.sum())} of {len(dead)}")
    if not fixed: return
    q = LP(lp.A, lp.c, cl, cu, np.where(dead, -np.inf, lp.rl), np.where(dead, np.inf, lp.ru), lp.off)
    st, x, y, cs, rs = run.solve(q, "model with forced columns fixed")
    if len(x) != len(cl) or not np.isfinite(x).all(): return
    k = {}
    if cs is not None: k = dict(colstat=run.tmp / "fcs.i1", rowstat=run.tmp / "frs.i1"); cs.tofile(k["colstat"]), rs.tofile(k["rowstat"])
    primal("xf", "as_is,vertex" if k else "as_is", x, **k)
    for scale in (1.0, 1e-2):
        for form in ("plain", "margin", "capped"):
            if good(): return
            i = interior(run.solve, q, x, y, form, scale)
            if i is None: continue
            # a move to a near bound can cost more than the error of the point: try smaller distances too
            for near in ("1e-9", "1e-12", "0"): primal(f"xf_{form}_{scale:g}_{near}", "blend", x, xint=run.put("xint", i[0]), width=run.put("wr", i[2]), near=near)
