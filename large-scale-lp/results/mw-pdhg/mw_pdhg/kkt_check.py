"""Independent FP64 check of a primal-dual point on the original LP. Uses only HiGHS (reader) and NumPy/SciPy, no code of mps_to_gpu or mw_pdhg.
usage: kkt_check.py model.mps[.gz|.bz2] PREFIX [PREFIX ...] [--tol 1e-6] [--cache DIR]
Reads PREFIX_x.f64, PREFIX_y.f64 (and PREFIX_rc.f64 if present): raw little-endian doubles, MPS order, min form (a MAX problem has c and the offset negated).
    pr_rel = ||max(0, rl-Ax, Ax-ru, l-x, x-u)||_2 / (1+||b||_2),  du_rel = ||z on sides without a finite bound||_2 / (1+||c||_2),  z = c - A'y,
    gap_rel = |P-D| / (1+|P|+|D|),  b_i = max(|rl_i|, |ru_i|) over finite sides.  y_i > 0 prices rl_i, y_i < 0 prices ru_i; a price on an infinite side counts in du.
Prints one JSON line per PREFIX. Exit 0 if every point passes at --tol, 1 if not, 2 for bad input."""
import sys, os, json, bz2, shutil, tempfile, argparse, hashlib, numpy as np, scipy.sparse as sp

def read(path, cache):
    key = None
    if cache:
        h = hashlib.sha256(); f = open(path, 'rb')
        while b := f.read(1 << 24): h.update(b)
        key = os.path.join(cache, h.hexdigest()+'.npz')
        if os.path.exists(key): z = np.load(key); return {k: z[k] for k in z.files}
    import highspy
    with tempfile.TemporaryDirectory(dir=cache or None) as tmp:
        p = path
        if open(path, 'rb').read(3) == b'BZh': # HiGHS has no bzip2 reader
            p = os.path.join(tmp, 'm.mps')
            with bz2.open(path) as a, open(p, 'wb') as b: shutil.copyfileobj(a, b, 1 << 24)
        H = highspy.Highs(); H.setOptionValue('output_flag', False); st = H.readModel(p)
        if st != highspy.HighsStatus.kOk: print(f'error: HiGHS reads {path} with status {st}', file=sys.stderr); sys.exit(2)
    L = H.getLp(); A = L.a_matrix_; f8 = lambda v: np.array(v, dtype='f8'); col = A.format_ == highspy.MatrixFormat.kColwise; d = dict(m=L.num_row_, n=L.num_col_, col=col, s=-1. if L.sense_ == highspy.ObjSense.kMaximize else 1., off=L.offset_, start=np.array(A.start_), index=np.array(A.index_), value=f8(A.value_), rl=f8(L.row_lower_), ru=f8(L.row_upper_), l=f8(L.col_lower_), u=f8(L.col_upper_), c=f8(L.col_cost_))
    if key: np.savez(key+'.tmp.npz', **d); os.replace(key+'.tmp.npz', key)
    return d

def check(d, pre):
    m, n, s = int(d['m']), int(d['n']), float(d['s']); A = (sp.csc_matrix if d['col'] else sp.csr_matrix)((d['value'], d['index'], d['start']), shape=(m, n)); rl, ru, l, u, c, off = d['rl'], d['ru'], d['l'], d['u'], s*d['c'], s*float(d['off'])
    def vec(q, k):
        v = np.fromfile(pre+q, '<f8')
        if len(v) != k: print(f'error: {pre+q} holds {len(v)} doubles, expected {k}', file=sys.stderr); sys.exit(2)
        return v
    x, y = vec('_x.f64', n), vec('_y.f64', m); ax = A@x; z = c-A.T@y; r = dict(prefix=pre, finite=bool(np.isfinite(x).all() and np.isfinite(y).all()))
    row = np.maximum(0, np.maximum(rl-ax, ax-ru)); box = np.maximum(0, np.maximum(l-x, x-u)); fin = lambda v: np.where(np.isfinite(v), abs(v), 0); b = np.maximum(fin(rl), fin(ru))
    def price(v, lo, hi): # value of the finite sides, and the part of v that has no finite side
        q = np.where(v > 0, lo, hi); bad = (v != 0) & ~np.isfinite(q); return float((v*np.where(np.isfinite(q), q, 0)).sum()), np.where(bad, abs(v), 0)
    Dy, by = price(y, rl, ru); Dz, bz = price(z, l, u); P = off+float(c@x); D = off+Dy+Dz; nm = lambda *v: float(np.sqrt(sum(float(q@q) for q in v))); mx = lambda v: float(v.max(initial=0.))
    r.update(P=P, D=D, primal_obj=s*P, dual_obj=s*D, pr_rel=nm(row, box)/(1+nm(b)), du_rel=nm(bz, by)/(1+nm(c)), gap_rel=abs(P-D)/(1+abs(P)+abs(D)), pr_inf=max(mx(row), mx(box)), du_inf=max(mx(bz), mx(by)), box_inf=mx(box), wrong_sign_rows=int((by > 0).sum()))
    if os.path.exists(pre+'_rc.f64'): r['rc_inf_error'] = mx(abs(vec('_rc.f64', n)-z))
    r['err'] = max(r['pr_rel'], r['du_rel'], r['gap_rel']) if r['finite'] else float('inf'); return r

if __name__ == '__main__':
    p = argparse.ArgumentParser(); p.add_argument('mps'); p.add_argument('prefix', nargs='+'); p.add_argument('--tol', type=float, default=1e-6); p.add_argument('--cache'); a = p.parse_args()
    if a.cache: os.makedirs(a.cache, exist_ok=True)
    d = read(a.mps, a.cache); ok = True
    for q in a.prefix: r = check(d, q); r.update(tol=a.tol, passed=r['err'] <= a.tol); ok &= r['passed']; print(json.dumps(r), flush=True)
    sys.exit(0 if ok else 1)
