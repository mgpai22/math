"""MW-PDHG: restarted reflected-Halpern PDHG with a diagonal metric, one GPU (CuPy + NVRTC). See DESIGN.md.
Every mode is a choice of positive weights u (columns) and v (rows); the steps are always
    tau_j = eta dc_j u_j / (|A|'(dr v))_j      sigma_i = eta dr_i v_i / (|A|(dc u))_i        (theorem multi_weight_stable)
computed in FP64 and rounded down. Iterations run on offsets from an FP64 anchor (x0, y0), in FP32 or FP64; all KKT numbers are FP64.
usage: mw_pdhg.py in.mwg PREFIX --time S [options]      writes PREFIX_{x,y}.red (reduced LP, FP64), PREFIX.json, PREFIX.jsonl
exit: 0 solved, 1 time or iteration limit, 2 bad input, 3 not enough GPU memory, 4 numerical failure"""
import argparse, ctypes, hashlib, json, math, os, shutil, subprocess, sys, time
import numpy as np, cupy as cp

ETA, CHUNK, STEP_LO, STEP_HI = .998, 16384, 1e-30, 1e30
SRC = r'''
typedef unsigned int u32; typedef unsigned short u16;
#define FN template<class F,bool AB> __device__ __forceinline__ F
#define IDX int r=blockIdx.x*256+threadIdx.x;if(r>=n)return
#define L(lab) (lab?lab[r]:0)
#if DICT  /* SELL-64: 28-bit column | 4 high code bits, 16 low code bits */
#define MAT(F) const int*sp,const u32*ci,const u16*vl,const F*va
FN seg(MAT(F),const F*x,int s){int k=s>>6,b=sp[k]+(s&63),e=sp[k+1];F t=0;for(;b<e;b+=64){u32 c=ci[b];F a=va[(c>>28)<<16|vl[b]];t+=(AB?fabs(a):a)*x[c&0xfffffffu];}return t;}
#else     /* CSR over segments */
#define MAT(F) const int*sp,const int*ci,const void*vl,const F*va
FN seg(MAT(F),const F*x,int s){F t=0;for(int b=sp[s],e=sp[s+1];b<e;b++)t+=(AB?fabs(va[b]):va[b])*x[ci[b]];return t;}
#endif
#define ROW(F) MAT(F),const int*lp,const F*tmp,int nl,int nls,int n
FN dot(ROW(F),const F*x,int r){if(r<nl){F t=0;for(int k=lp[r],e=lp[r+1];k<e;k++)t+=tmp[k];return t;}return seg<F,AB>(sp,ci,vl,va,x,nls+r-nl);}
#define DOT(F,AB,v) dot<F,AB>(sp,ci,vl,va,lp,tmp,nl,nls,n,v,r)
extern "C" {
#define BOTH(F,S) \
__global__ void segs##S(MAT(F),const F*x,F*out,int n){IDX;out[r]=seg<F,false>(sp,ci,vl,va,x,r);} \
__global__ void seg2##S(const int*g,const F*in,F*out,int n){IDX;F t=0;for(int k=g[r],e=g[r+1];k<e;k++)t+=in[k];out[r]=t;} \
__global__ void mv##S(ROW(F),const F*x,F*out){IDX;out[r]=DOT(F,false,x);} \
/* x-step on offsets, lo=l-x0, hi=u-x0, cb=c-A'y0. The next iterate is dx=w(2x^-x), so the y-step reads 2x^-x as dx/w. */ \
__global__ void pstep##S(ROW(F),const F*__restrict__ dy,F*__restrict__ dx,F*__restrict__ xh,const F*cb,const F*lo,const F*hi,const F*T,F w,int hat){ \
  IDX;F o=dx[r],v=o-T[r]*(cb[r]-DOT(F,false,dy)),b=lo[r];if(v<b)v=b;b=hi[r];if(v>b)v=b;dx[r]=w*(2*v-o);if(hat)xh[r]=v;} \
/* y-step on offsets, bl=rl-Ax0, bu=ru-Ax0: the point of [o-s(a-bl), o-s(a-bu)] nearest to y=0 */ \
__global__ void dstep##S(ROW(F),const F*__restrict__ dx,F*__restrict__ dy,F*__restrict__ yh,const F*bl,const F*bu,const F*y0,const F*S_,F w,int hat){ \
  IDX;F a=DOT(F,false,dx)/w,o=dy[r],s=S_[r],v=-y0[r],p=o-s*(a-bl[r]);if(v<p)v=p;p=o-s*(a-bu[r]);if(v>p)v=p;dy[r]=w*(2*v-o);if(hat)yh[r]=v;} \
__global__ void anchor_x##S(const double*c,const double*ay,const double*l,const double*u,const double*x0,F*cb,F*lo,F*hi,F*dx,int n){IDX;double x=x0[r];cb[r]=(F)(c[r]-ay[r]);lo[r]=(F)(l[r]-x);hi[r]=(F)(u[r]-x);dx[r]=0;} \
__global__ void anchor_y##S(const double*rl,const double*ru,const double*ax,const double*y0,F*bl,F*bu,F*yf,F*dy,int n){IDX;double a=ax[r];bl[r]=(F)(rl[r]-a);bu[r]=(F)(ru[r]-a);yf[r]=(F)y0[r];dy[r]=0;} \
/* a point on a bound (or a zero price) is restored exactly */ \
__global__ void recon_x##S(const double*x0,const F*d,const F*lo,const F*hi,const double*l,const double*u,double*X,int n){IDX;double x;if(d[r]==lo[r])x=l[r];else if(d[r]==hi[r])x=u[r];else{x=x0[r]+d[r];if(x<l[r])x=l[r];if(x>u[r])x=u[r];}X[r]=x;} \
__global__ void recon_y##S(const double*y0,const F*d,const F*yf,const double*rl,const double*ru,double*Y,int n){IDX;double y=d[r]==-yf[r]?0.:y0[r]+d[r];if(isinf(rl[r])&&y>0)y=0;if(isinf(ru[r])&&y<0)y=0;Y[r]=y;} \
__global__ void diff##S(const F*a,F*b,int n){IDX;b[r]=a[r]-b[r];} \
/* E <- g E + (1-g) (h/d)^2/mean, w <- clip(E^p) with a limited change of log w */ \
__global__ void shape##S(double*E,const F*h,const double*d,const double*mean,const int*lab,double*w,double g,double p,double lo,double hi,double down,double up,int n){ \
  IDX;double v=h[r]/d[r],e=g*E[r]+(1-g)*(v*v/mean[L(lab)]),z=pow((F)e,(F)p),o=w[r];E[r]=e;z=z>hi?hi:z>lo?z:lo;double a=o*down,b=o*up;w[r]=z<a?a:z>b?b:z;} \
__global__ void quad##S(const F*h,const double*d,const double*w,double*out,int n){IDX;double v=h[r];out[r]=v*v/(d[r]*w[r]);} \
__global__ void steps##S(const double*d,const double*w,const double*om,const int*lab,const double*sum,F*out,double eta,int n){ \
  IDX;double t=d[r]*w[r]*om[L(lab)]*eta;t=sum[r]>0?t/sum[r]:t*d[r];F f=(F)t;if((double)f>t)f=nextafter(f,(F)0);out[r]=f;}
BOTH(float,4) BOTH(double,8)
__global__ void segsa(MAT(double),const double*x,double*out,int n){IDX;out[r]=seg<double,true>(sp,ci,vl,va,x,r);}
__global__ void mva(ROW(double),const double*x,double*out){IDX;out[r]=DOT(double,true,x);}
__global__ void scale(const double*d,const double*w,const double*om,const int*lab,double*out,int n){IDX;out[r]=d[r]*w[r]*om[L(lab)];}
/* deterministic reductions: one block per chunk [cs[b],cs[b+1]) of the index list ord; NS sums, then NM maxima of values >= 0 */
#define RED const int*cs,const int*ord,double*out
#define REDUCE(NS,NM,...) __shared__ double sh[256][NS+NM];double v[NS+NM];for(int q=0;q<NS+NM;q++)v[q]=0;int b=blockIdx.x; \
  for(int k=cs[b]+threadIdx.x;k<cs[b+1];k+=256){int r=ord?ord[k]:k;__VA_ARGS__} for(int q=0;q<NS+NM;q++)sh[threadIdx.x][q]=v[q];__syncthreads(); \
  int q=threadIdx.x;if(q<NS+NM){double t=0;for(int k=0;k<256;k++){double z=sh[k][q];t=q<NS?t+z:(z>t?z:t);}out[b*(NS+NM)+q]=t;}
__global__ void kkt_x(RED,const double*X,const double*ay,const double*c,const double*l,const double*u,const double*dc,const double*c1,int mix){
  REDUCE(4,1,double z=c[r]-ay[r],s=z>0?l[r]:u[r];v[0]+=c[r]*X[r];if(isfinite(s))v[1]+=z*s;else if(z!=0){v[2]+=z*z;if(mix){double d=z*dc[r];v[3]+=d*d/c1[r];}z=fabs(z);if(z>v[4])v[4]=z;})}
__global__ void kkt_y(RED,const double*Y,const double*ax,const double*rl,const double*ru,const double*dr,const double*r1,int mix){
  REDUCE(3,1,double y=Y[r],a=ax[r],z=rl[r]-a,t=a-ru[r];if(y!=0)v[0]+=y*(y>0?rl[r]:ru[r]);if(t>z)z=t;if(z>0){v[1]+=z*z;if(mix){double d=z*dr[r];v[2]+=d*d/r1[r];}if(z>v[3])v[3]=z;})}
#define RBOTH(F,S) \
__global__ void fp_x##S(RED,const F*d,const F*T){REDUCE(1,0,double z=d[r];v[0]+=z*z/T[r];)} \
__global__ void fp_y##S(RED,const F*d,const F*T,const F*ax){REDUCE(2,0,double z=d[r];v[0]+=z*z/T[r];v[1]+=z*ax[r];)} \
__global__ void move##S(RED,const F*h,const double*d,const double*w){REDUCE(1,0,double z=h[r]/d[r];v[0]+=z*z*w[r];)} \
__global__ void target##S(RED,const F*h,const double*d,const double*s,const double*bt,const double*bu){REDUCE(2,0,double z=h[r],a=d[r]*s[r];v[0]+=a*bt[r];v[1]+=z*z*bu[r]/a;)} \
__global__ void range##S(RED,const F*a){REDUCE(1,2,double z=a[r];v[0]+=!(z>0);if(z>v[1])v[1]=z;if(1/z>v[2])v[2]=1/z;)}
RBOTH(float,4) RBOTH(double,8)
__global__ void wsum(RED,const double*a,const double*d,const double*w){REDUCE(2,1,double z=a[r]*d[r];v[0]+=a[r]*a[r];v[1]+=z*z/w[r];v[2]=w[r]>v[2]?w[r]:v[2];)}
__global__ void minmax(RED,const double*a){REDUCE(1,2,double z=a[r];v[0]+=z;if(z>v[1])v[1]=z;if(1/z>v[2])v[2]=1/z;)}
}
'''


def fail(code, msg):
    print('error: '+msg, file=sys.stderr); sys.exit(code)


class Mwg:
    """Memory-mapped .mwg file."""
    def __init__(s, path):
        try: b = np.memmap(path, mode='r', dtype='u1')
        except (OSError, ValueError) as e: fail(2, f'cannot read {path}: {e}')
        if len(b) < 16 or bytes(b[:8]) != b'MWGPU001': fail(2, f'{path} is not a .mwg file')
        k = int(b[8:16].view('<i8')[0]); s.h = json.loads(bytes(b[16:16+k])); s.a = {}
        for q in s.h['arrays']:
            o = 16+k+q['at']; t = np.dtype(q['dtype']); e = o+t.itemsize*q['count']
            if e > len(b): fail(2, f'{path} is cut off')
            s.a[q['name']] = np.frombuffer(b[o:e], t)


class Side:
    """Rows or columns, split into chunks with one block label each."""
    def __init__(s, size, lab, K):
        s.n = size; s.lab = s.ord = None
        if K > 1:
            s.lab = cp.asarray(lab); s.ord = cp.argsort(s.lab, kind='stable').astype('i4'); cnt = np.bincount(lab, minlength=K)
        else: cnt = np.array([size])
        e = np.concatenate([[0], np.cumsum(cnt)]); cs, s.blk = [], []
        for k in range(K):
            c = range(int(e[k]), int(e[k+1]), CHUNK); cs += c; s.blk += [k]*len(c)
        s.nb = len(cs); s.cs = cp.asarray(np.array(cs+[size], 'i4')); s.blk = np.array(s.blk, 'i8')


class Call:
    """A kernel launch with its arguments bound once. A repeated launch costs one driver call; `v` holds the argument values and may be changed in between."""
    launch = None
    def __init__(s, fn, blocks, args):
        if Call.launch is None: Call.launch = ctypes.CDLL('libcuda.so.1').cuLaunchKernel; Call.launch.argtypes = [ctypes.c_void_p]+[ctypes.c_uint]*7+[ctypes.c_void_p]*3
        C = {float: ctypes.c_double, np.float64: ctypes.c_double, np.float32: ctypes.c_float, np.int32: ctypes.c_int}; s.keep = args
        s.v = [ctypes.c_void_p(a.data.ptr) if isinstance(a, cp.ndarray) else ctypes.c_void_p(0) if a is None else C[type(a)](a) for a in args]
        s.a = (fn.kernel.ptr, blocks, 1, 1, 256, 1, 1, 0, cp.cuda.get_current_stream().ptr or None, (ctypes.c_void_p*len(args))(*(ctypes.addressof(z) for z in s.v)), None)
    def __call__(s):
        e = Call.launch(*s.a)
        if e: raise RuntimeError(f'cuLaunchKernel: error {e}')


class Engine:
    def __init__(s, P, a):
        h, A = P.h, P.a; s.a = a; s.m, s.n = m, n = h['m'], h['n']; s.dict = h['format'] == 'dict'
        s.blocks = a.mode in ('auto', 'both'); s.shape = a.mode in ('diag', 'both')
        s.K = K = max(int(A['row_lab'].max()), int(A['col_lab'].max()))+1 if s.blocks else 1
        s.need(h, K, a.prec)
        mod = cp.RawModule(code=SRC, options=('-std=c++17', f'-DDICT={int(s.dict)}')); s.fn = {}; s.mod = mod
        s.R, s.C = s.matrix(A, 'R_', m), s.matrix(A, 'C_', n)
        if s.dict: s.R['va8'] = s.C['va8'] = cp.asarray(A['dict'])
        g = lambda k: cp.asarray(A[k]); s.rl, s.ru, s.l, s.u, s.c, s.dr, s.dc = (g(k) for k in ('rl', 'ru', 'l', 'u', 'c', 'dr', 'dc'))
        s.row, s.col = Side(m, A['row_lab'], K), Side(n, A['col_lab'], K); s.buf = cp.empty(12*(s.row.nb+s.col.nb)); s.pend = []; s.used = 0
        f8 = cp.empty; s.X, s.x0, s.Xb, s.ay, s.tn = (f8(n) for _ in range(5)); s.Y, s.y0, s.Yb, s.ax, s.tm, s.bt = (f8(m) for _ in range(6))
        s.wu, s.ws = cp.ones(n), cp.ones(m); s.Ex, s.Ey = (cp.zeros(n), cp.zeros(m)) if s.shape else (None, None); s.one = cp.ones(1)
        s.r1, s.c1 = f8(m), f8(n) # row and column sums of B0 = dr |A| dc; an empty row or column counts as 1
        s.absmv(s.R, s.dc, s.r1); s.r1 *= s.dr; s.r1[s.r1 == 0] = 1; s.absmv(s.C, s.dr, s.c1); s.c1 *= s.dc; s.c1[s.c1 == 0] = 1
        s.alloc(a.prec)
        # norms: the stopping test uses the smaller of the reduced and the original norm
        w = cp.where(cp.isfinite(s.rl), abs(s.rl), 0); w = cp.maximum(w, cp.where(cp.isfinite(s.ru), abs(s.ru), 0)); s.red('wsum', s.row, 2, 1, w, s.dr, s.r1); s.red('wsum', s.col, 2, 1, s.c, s.dc, s.c1); s.red('move8', s.row, 1, 0, s.dr, s.dr, s.r1); s.red('move8', s.col, 1, 0, s.dc, s.dc, s.c1)
        (B, _), (Cq, _), (Rs, _), (Cs, _) = s.fetch(); del w
        s.nb, s.nc = 1+min(math.sqrt(B[:, 0].sum()), h['orig']['b2']), 1+min(math.sqrt(Cq[:, 0].sum()), h['orig']['c2'])
        s.bk, s.ck, s.sr, s.sc = np.sqrt(B[:, 1]), np.sqrt(Cq[:, 1]), Rs[:, 0], Cs[:, 0]; b, c = math.sqrt(B[:, 1].sum()), math.sqrt(Cq[:, 1].sum())
        s.om0 = a.w0 or (c/b if b > 0 and c > 0 else 1.); s.om = np.full(K, s.om0); s.es = np.zeros(K); s.stuck = [0]*K; s.off = h['offset']; s.it = s.k = s.nr = 0
        s.weights(); cp.get_default_memory_pool().free_all_blocks()

    def need(s, h, K, prec):
        m, n, q = h['m'], h['n'], h['stored']; w = 4 if prec == 'mixed' else 8
        s.vram = (6 if s.dict else 16)*q+8*(15*n+15*m)+w*8*(n+m)+(8*(n+m) if K > 1 else 0)+(64 << 20); free, tot = cp.cuda.runtime.memGetInfo()
        if s.vram > free: fail(3, f'this LP needs about {s.vram/2**30:.2f} GiB of GPU memory, {free/2**30:.2f} of {tot/2**30:.2f} GiB are free')

    def matrix(s, A, p, n):
        lp = A[p+'lp'].astype('i8'); nls = int(lp[-1]); M = dict(sp=cp.asarray(A[p+'sp']), ci=cp.asarray(A[p+'ci']), vl=cp.asarray(A[p+'vl']) if s.dict else None, va8=None if s.dict else cp.asarray(A[p+'va']), n=n, nl=len(lp)-1, nls=nls, n2=0, g=None)
        if nls and np.diff(lp).max() > 64: # rows with more than 64 segments: a second level of partial sums
            cnt = (np.diff(lp)+63)//64; l2 = np.concatenate([[0], np.cumsum(cnt)]); start = np.repeat(lp[:-1], cnt)+64*(np.arange(l2[-1])-np.repeat(l2[:-1], cnt)); M['g'] = cp.asarray(np.append(start, nls).astype('i4')); M['n2'] = int(l2[-1]); lp = l2
        M['lp'] = cp.asarray(lp.astype('i4')); M['t8'] = cp.empty(max(nls, 1)); M['u8'] = cp.empty(M['n2']) if M['n2'] else M['t8']; return M

    def alloc(s, prec):
        s.prec = prec; s.F, s.S = F, S = (np.float32, '4') if prec == 'mixed' else (np.float64, '8'); e = lambda k: cp.empty(k, F)
        s.dx = s.xh = s.xp = s.cb = s.lo = s.hi = s.T = s.dy = s.yh = s.yp = s.bl = s.bu = s.yf = s.axf = s.Sg = None; cp.get_default_memory_pool().free_all_blocks()
        s.dx, s.xh, s.xp, s.cb, s.lo, s.hi, s.T = (e(s.n) for _ in range(7)); s.dy, s.yh, s.yp, s.bl, s.bu, s.yf, s.axf, s.Sg = (e(s.m) for _ in range(8))
        for M in (s.R, s.C):
            M['va4'] = None
            if S == '4': M['va4'] = M['va8'].astype('f4') if not s.dict or M is s.R else s.R['va4']; M['t4'] = cp.empty(max(M['nls'], 1), 'f4'); M['u4'] = cp.empty(M['n2'], 'f4') if M['n2'] else M['t4']

    # ---- launches
    def call(s, name, blocks, *args):
        if name not in s.fn: s.fn[name] = s.mod.get_function(name)
        return Call(s.fn[name], blocks, args)
    def go(s, name, n, *args): s.call(name, (n+255)//256, *args, np.int32(n))()
    def plan(s, name, M, x, S, seg, *rest):
        """The launches of one product with M, ending in kernel `name`."""
        mat = (M['sp'], M['ci'], M['vl'], M['va'+S]); L = []; i = lambda k: np.int32(M[k])
        if M['nls']: L.append(s.call(seg, (M['nls']+255)//256, *mat, x, M['t'+S], i('nls')))
        if M['n2']: L.append(s.call('seg2'+S, (M['n2']+255)//256, M['g'], M['t'+S], M['u'+S], i('n2')))
        return L+[s.call(name, (M['n']+255)//256, *mat, M['lp'], M['u'+S], i('nl'), i('nls'), i('n'), x, *rest)]
    def mv(s, M, x, out):
        S = '4' if x.dtype == np.float32 else '8'
        for c in s.plan('mv'+S, M, x, S, 'segs'+S, out): c()
    def absmv(s, M, x, out):
        for c in s.plan('mva', M, x, '8', 'segsa', out): c()
    def red(s, name, side, ns, nm, *args):
        s.call(name, side.nb, side.cs, side.ord, s.buf[s.used:], *args)(); s.pend.append((side, s.used, ns, nm)); s.used += side.nb*(ns+nm)
    def fetch(s): # one transfer for all pending reductions -> [(sums per block, maxima)]
        h = s.buf[:s.used].get(); out = []
        for side, o, ns, nm in s.pend: v = h[o:o+side.nb*(ns+nm)].reshape(side.nb, ns+nm); t = np.zeros((s.K, ns)); np.add.at(t, side.blk, v[:, :ns]); out.append((t, v[:, ns:].max(0) if nm else None))
        s.pend = []; s.used = 0; return out

    # ---- metric
    def weights(s):
        """Steps for the current (u, s, omega). self.tm must not be in use."""
        om = cp.asarray(s.om); lr = s.row.lab
        s.go('scale', s.n, s.dc, s.wu, s.one, None, s.tn); s.absmv(s.R, s.tn, s.tm); s.go('steps'+s.S, s.m, s.dr, s.ws, om, lr, s.tm, s.Sg, ETA)
        s.go('scale', s.m, s.dr, s.ws, om, lr, s.tm); s.absmv(s.C, s.tm, s.tn); s.go('steps'+s.S, s.n, s.dc, s.wu, s.one, None, s.tn, s.T, ETA)
        if s.prec == 'mixed':
            s.red('range4', s.col, 1, 2, s.T); s.red('range4', s.row, 1, 2, s.Sg); r = s.fetch()
            if any(t[:, 0].sum() or not q[0] < STEP_HI or not q[1] < 1/STEP_LO for t, q in r): s.fp64('a step size left the FP32 range'); s.weights()

    def reweight(s, kk):
        """New shapes and block weights from the last movement x^-x0, y^-y0 (offsets xh, yh)."""
        a = s.a; S = s.S; lim = 700. if not a.settle or s.nr < a.settle else 3/(s.nr-a.settle+1)**1.5
        lr, lc = s.row.lab, s.col.lab
        if s.shape:
            s.red('move'+S, s.col, 1, 0, s.xh, s.dc, s.c1); s.red('move'+S, s.row, 1, 0, s.yh, s.dr, s.r1); (X, _), (Y, _) = s.fetch(); g = a.ema if s.nr else 0.
            mx, my = (cp.asarray(np.maximum(v[:, 0]/np.maximum(w, 1e-300), 1e-300)) for v, w in ((X, s.sc), (Y, s.sr)))
            for E, h, d, q, lab, w, n in ((s.Ex, s.xh, s.dc, mx, lc, s.wu, s.n), (s.Ey, s.yh, s.dr, my, lr, s.ws, s.m)): s.go('shape'+S, n, E, h, d, q, lab, w, g, a.beta/2, 1/a.kappa, a.kappa, math.exp(-lim), math.exp(lim))
        s.go('quad'+S, s.n, s.xh, s.dc, s.wu, s.tn); s.absmv(s.R, s.tn, s.bt); s.go('scale', s.n, s.dc, s.wu, s.one, None, s.tn); s.absmv(s.R, s.tn, s.tm)
        s.red('target'+S, s.row, 2, 0, s.yh, s.dr, s.ws, s.bt, s.tm); (Z, _), = s.fetch(); den, num = Z.T
        for b in range(s.K):
            if not (den[b] > 1e-32 and num[b] > 1e-32): continue
            e = .5*math.log(num[b]/den[b])-math.log(s.om[b])
            if a.ctl == 'pid': s.es[b] = .3*s.es[b]+e; d = .99*e+.01*s.es[b]
            else:
                r = math.log((kk['pb'][b]/(1+s.bk[b])+1e-12)/(kk['db'][b]/(1+s.ck[b])+1e-12)); d = .5*e
                if (r > 2.3 and d < 0) or (r < -2.3 and d > 0): d = 0 # never help a residual that already dominates 10 : 1
                d += .2*math.copysign(max(abs(r)-2.3, 0), r)
            s.om[b] = min(max(s.om[b]*math.exp(min(max(d, -lim), lim)), 1e-5*s.om0), 1e5*s.om0); s.stuck[b] = s.stuck[b]+1 if s.om[b] in (1e-5*s.om0, 1e5*s.om0) else 0
            if s.stuck[b] == 3: print(f'it {s.it}: the weight of block {b} stays at its limit {s.om[b]:.1e}', flush=True)
        s.weights()

    # ---- iteration
    def anchor(s, products):
        """Restart from (X, Y). products: ax = A X and ay = A'Y are current."""
        s.x0[:] = s.X; s.y0[:] = s.Y
        if not products: s.mv(s.R, s.X, s.ax); s.mv(s.C, s.Y, s.ay)
        s.go('anchor_x'+s.S, s.n, s.c, s.ay, s.l, s.u, s.x0, s.cb, s.lo, s.hi, s.dx); s.go('anchor_y'+s.S, s.m, s.rl, s.ru, s.ax, s.y0, s.bl, s.bu, s.yf, s.dy); s.k = 0
        P = s.plan('pstep'+s.S, s.C, s.dy, s.S, 'segs'+s.S, s.dx, s.xh, s.cb, s.lo, s.hi, s.T, s.F(0), np.int32(0)); s.loop = P+s.plan('dstep'+s.S, s.R, s.dx, s.S, 'segs'+s.S, s.dy, s.yh, s.bl, s.bu, s.yf, s.Sg, s.F(0), np.int32(0)); s.steps = (P[-1].v, s.loop[-1].v)
    def advance(s, stop):
        """Iterate until s.it is a multiple of the check interval (or `stop`); the last iteration also stores x^, y^. Returns the fixed-point residual."""
        to = s.it+1 if s.k == 0 else min((s.it//s.a.check+1)*s.a.check, stop); (*_, wx, hx), (*_, wy, hy) = s.steps; hx.value = hy.value = 0; loop = s.loop
        while s.it < to:
            wx.value = wy.value = (s.k+1)/(s.k+2)
            if s.it+1 == to: s.xp[:] = s.dx; s.yp[:] = s.dy; hx.value = hy.value = 1
            for launch in loop: launch()
            s.it += 1; s.k += 1
        # ||(x^,y^)-(x,y)||_M^2 with M = [[1/tau, A'], [A, 1/sigma]]; the cross term has a plus sign
        s.go('diff'+s.S, s.n, s.xh, s.xp); s.go('diff'+s.S, s.m, s.yh, s.yp); s.mv(s.R, s.xp, s.axf)
        s.red('fp_x'+s.S, s.col, 1, 0, s.xp, s.T); s.red('fp_y'+s.S, s.row, 2, 0, s.yp, s.Sg, s.axf); (x, _), (y, _) = s.fetch()
        r2 = float(x.sum()+y[:, 0].sum()+2*y[:, 1].sum()); return math.sqrt(r2) if r2 > 0 else (0. if r2 <= 0 else math.nan)
    def kkt(s):
        s.go('recon_x'+s.S, s.n, s.x0, s.xh, s.lo, s.hi, s.l, s.u, s.X); s.go('recon_y'+s.S, s.m, s.y0, s.yh, s.yf, s.rl, s.ru, s.Y); return s.evaluate()
    def evaluate(s):
        s.mv(s.R, s.X, s.ax); s.mv(s.C, s.Y, s.ay); mix = np.int32(s.a.ctl == 'mix')
        s.red('kkt_x', s.col, 4, 1, s.X, s.ay, s.c, s.l, s.u, s.dc, s.c1, mix); s.red('kkt_y', s.row, 3, 1, s.Y, s.ax, s.rl, s.ru, s.dr, s.r1, mix); (x, xi), (y, yi) = s.fetch()
        P = s.off+float(x[:, 0].sum()); D = s.off+float(x[:, 1].sum()+y[:, 0].sum()); k = dict(P=P, D=D, pr_rel=math.sqrt(y[:, 1].sum())/s.nb, du_rel=math.sqrt(x[:, 2].sum())/s.nc, gap_rel=abs(P-D)/(1+abs(P)+abs(D)), pr_inf=float(yi[0]), du_inf=float(xi[0]))
        k['err'] = max(k['pr_rel'], k['du_rel'], k['gap_rel']); k['pb'], k['db'] = np.sqrt(y[:, 2]), np.sqrt(x[:, 3]); return k
    def fp64(s, why):
        print(f'it {s.it}: continuing in FP64 ({why})', flush=True); s.fell = [s.it, why]; s.a.prec = 'fp64'; s.alloc('fp64')


class Smi:
    """Clock and temperature log of the GPU while the solver runs."""
    def __init__(s, path):
        s.path = path; s.p = None; exe = next((q for q in ('/usr/lib/wsl/lib/nvidia-smi', shutil.which('nvidia-smi')) if q and os.path.exists(q)), None)
        if exe: s.f = open(path, 'w'); s.p = subprocess.Popen([exe, '--query-gpu=clocks.sm,clocks.mem,temperature.gpu,power.draw,memory.used,driver_version', '--format=csv,noheader,nounits', '-l', '5'], stdout=s.f, stderr=subprocess.DEVNULL)
    def stop(s):
        if not s.p: return {}
        s.p.kill(); s.p.wait(); s.f.close(); v = [q.strip().split(', ') for q in open(s.path) if q.count(',') == 5]
        try: t = np.array([[float(z) for z in q[:5]] for q in v]); return dict(driver=v[0][5], clock_min=t[:, 0].min(), clock_mean=round(t[:, 0].mean(), 1), mem_clock_mean=round(t[:, 1].mean(), 1), temp_start=t[0, 2], temp_max=t[:, 2].max(), power_mean=round(t[:, 3].mean(), 1))
        except (ValueError, IndexError): return {}


def options(argv):
    p = argparse.ArgumentParser(description='diagonally weighted PDHG on one GPU'); A = p.add_argument; pos = lambda t: lambda v: t(v) if t(v) > 0 else p.error(f'{v} must be positive')
    A('mwg'); A('out'); A('--time', type=float, required=True); A('--tol', type=float, default=1e-6); A('--iters', type=int, default=2**62)
    A('--mode', choices=('diag', 'scalar', 'auto', 'both'), default='diag'); A('--ctl', choices=('pid', 'mix'), default='pid'); A('--beta', type=float, default=.75); A('--kappa', type=pos(float), default=100.); A('--ema', type=float, default=.7)
    A('--prec', choices=('mixed', 'fp64'), default='mixed'); A('--check', type=pos(int), default=100); A('--kmax', type=int, default=20000); A('--settle', type=int, default=50); A('--w0', type=float, default=0.)
    A('--x'); A('--y'); A('--no-stop', action='store_true'); A('--last', action='store_true', help='write the last point instead of the best one'); A('--snap', action='store_true', help='with --no-stop: also write the first point at 1e-4, 1e-6 and 1e-8'); A('--log-every', type=float, default=10.); a = p.parse_args(argv)
    if a.kappa < 1: p.error('--kappa must be at least 1')
    if not 0 <= a.ema < 1: p.error('--ema must be in [0, 1)')
    return a


def solve(a):
    t0 = time.perf_counter(); lp = Mwg(a.mwg); h = lp.h; t_read = time.perf_counter()-t0; tols = sorted({1e-4, 1e-6, 1e-8, a.tol}, reverse=True); sg = -1. if h['sense'] == 'max' else 1.
    sha = hashlib.sha256(); [sha.update(memoryview(np.memmap(a.mwg, mode='r', dtype='u1'))[o:o+(1 << 26)]) for o in range(0, os.path.getsize(a.mwg), 1 << 26)]; t1 = time.perf_counter(); t_hash = t1-t0-t_read
    def write(tag, X, Y):
        for v, q, z in ((X, 'col_perm', 'x'), (Y, 'row_perm', 'y')): w = np.empty(len(v)); w[lp.a[q]] = cp.asnumpy(v); w.tofile(f'{a.out}{tag}_{z}.red')
    def finish(code, status, E, best, hit, ts, smi):
        J = dict(status=status, sense=h['sense'], primal_obj=sg*best['P'], dual_obj=sg*best['D'], **{q: best[q] for q in ('pr_rel', 'du_rel', 'gap_rel', 'pr_inf', 'du_inf')}, best_iter=best['it'], iters=E.it if E else 0, restarts=E.nr if E else 0,
                 time=dict(read=t_read, hash=t_hash, setup=ts, solve=best['t_end'], total=time.perf_counter()-t0-t_hash), first_hit={f'{t:g}': hit.get(t) for t in tols}, options=vars(a), prec_end=E.prec if E else None, fp64_fallback=getattr(E, 'fell', None), K=E.K if E else 1,
                 omega=E.om.tolist() if E else [], vram_bytes=cp.get_default_memory_pool().total_bytes(), vram_estimate=E.vram if E else 0, mwg_sha256=sha.hexdigest(), mps_sha256=h['mps_sha256'], red_sha256=h['red_sha256'], m=h['m'], n=h['n'], nnz=h['nnz'], format=h['format'], host=os.uname().nodename, solver_sha256=hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest(), gpu=dict(name=cp.cuda.runtime.getDeviceProperties(0)['name'].decode(), **smi))
        json.dump(J, open(a.out+'.json', 'w'), indent=1); print(f"{status}: P={J['primal_obj']:.10e} D={J['dual_obj']:.10e} pr={J['pr_rel']:.2e} du={J['du_rel']:.2e} gap={J['gap_rel']:.2e} it={J['iters']} restarts={J['restarts']} solve={J['time']['solve']:.2f}s", flush=True); return code
    if not h['m'] or not h['n']: # nothing to iterate on: every column sits at its best bound
        c, l, u = lp.a['c'], lp.a['l'], lp.a['u']; x = np.where(c > 0, l, np.where(c < 0, u, np.clip(0, l, u))); bad = ~np.isfinite(x); viol = max(0., float(lp.a['rl'].max(initial=-np.inf)), float((-lp.a['ru']).max(initial=-np.inf)))
        if bad.any() or viol > 0: x[bad] = 0; status, code = ('unbounded', 4) if bad.any() else ('infeasible', 4)
        else: status, code = 'solved', 0
        P = h['offset']+float(c@x); write('', cp.asarray(x), cp.zeros(h['m'])); return finish(code, status, None, dict(P=P, D=P, pr_rel=viol, du_rel=0., gap_rel=0., pr_inf=viol, du_inf=0., it=0, t_end=0.), {}, 0., {})
    E = Engine(lp, a)
    for q, d, o, lo, hi in ((a.x, E.X, 'col_perm', E.l, E.u), (a.y, E.Y, 'row_perm', None, None)):
        if q:
            v = np.fromfile(q, '<f8')
            if len(v) != len(d): fail(2, f'{q} holds {len(v)} values, the reduced LP needs {len(d)}')
            d[:] = cp.asarray(v[lp.a[o]])
        else: d[:] = 0
        if lo is not None: d[:] = cp.clip(d, lo, hi)
    E.Y[cp.isinf(E.rl) & (E.Y > 0)] = 0; E.Y[cp.isinf(E.ru) & (E.Y < 0)] = 0; E.anchor(False); cp.get_default_memory_pool().free_all_blocks(); cp.cuda.get_current_stream().synchronize()
    ts = time.perf_counter()-t1; smi = Smi(a.out+'.gpu.csv'); log = open(a.out+'.jsonl', 'w'); hit = {}; best = None; rfirst = rlast = math.inf; seen = -10**9; ring = []; pause = 0.; tp = -1e9; code, status = 1, 'limit'
    print(f"{h['name']}: {E.m} x {E.n}, {h['nnz']} nonzeros, {h['format']}, {E.prec}, mode={a.mode} ctl={a.ctl} beta={a.beta:g} kappa={a.kappa:g} K={E.K} w0={E.om0:.3e} setup={ts:.2f}s vram={cp.get_default_memory_pool().total_bytes()/2**30:.2f}GiB", flush=True); t2 = time.perf_counter()
    while True:
        r = E.advance(a.iters); it = E.it
        if E.k == 1: rfirst, rlast = r, math.inf
        t = time.perf_counter()-t2-pause; stop = t > a.time or it >= a.iters
        restart = E.k > 1 and (r <= .2*rfirst or (r <= .8*rfirst and r > rlast) or E.k >= max(a.check, .36*it) or (E.prec == 'mixed' and E.k >= a.kmax))
        if restart or stop or it == 1 or it-seen >= max(a.check, .05*it):
            kk = E.kkt(); seen = it; t = time.perf_counter()-t2-pause; e = kk['err']
            if not math.isfinite(e+r):
                code, status = 4, 'numerical failure'
                if best is None: E.X[:] = E.x0; E.Y[:] = E.y0; best = dict(E.evaluate(), it=it); E.Xb[:] = E.X; E.Yb[:] = E.Y
                best['t_end'] = t; break
            if best is None or e < best['err'] or (stop and a.last): best = dict(kk, it=it); E.Xb[:] = E.X; E.Yb[:] = E.Y
            for q in tols:
                if e <= q and q not in hit:
                    hit[q] = [it, round(t, 4)]
                    if a.snap: w = time.perf_counter(); write(f'.{q:g}', E.X, E.Y); pause += time.perf_counter()-w
            done = e <= a.tol and not a.no_stop; rec = dict(it=it, t=round(t, 4), k=E.k, restarts=E.nr, restart=bool(restart), **{q: kk[q] for q in ('P', 'D', 'pr_rel', 'du_rel', 'gap_rel', 'pr_inf', 'du_inf')}, r=r, omega=[float(E.om.min()), float(np.median(E.om)), float(E.om.max())])
            if restart and E.shape: E.red('minmax', E.col, 1, 2, E.wu); E.red('minmax', E.row, 1, 2, E.ws); (_, p), (_, q) = E.fetch(); rec.update(u=[float(1/p[1]), float(p[0])], s=[float(1/q[1]), float(q[0])])
            log.write(json.dumps(rec)+'\n')
            if t-tp >= a.log_every or done or stop: tp = t; log.flush(); print(f"{it:9d} {t:8.1f}s P={sg*kk['P']:.8e} D={sg*kk['D']:.8e} pr={kk['pr_rel']:.1e} du={kk['du_rel']:.1e} gap={kk['gap_rel']:.1e} fp={r:.1e} k={E.k} nr={E.nr} w={rec['omega'][0]:.1e}..{rec['omega'][2]:.1e}", flush=True)
            if done: code, status = 0, 'solved'
            if done or stop: best['t_end'] = t; break
            if restart:
                if E.prec == 'mixed': # FP32 floor: the residual still falls but the KKT error does not follow
                    ring.append((best['err'], rfirst))
                    if len(ring) > 10 and best['err'] > .5*ring[-11][0] and rfirst < .5*ring[-11][1] and best['err'] < 1e-3: ring = []; E.fp64_next = True
                E.reweight(kk)
                if getattr(E, 'fp64_next', False): E.fp64_next = False; E.fp64('mixed precision stalled'); E.weights()
                E.anchor(True); E.nr += 1; continue
        rlast = r
    if a.no_stop and a.tol in hit and code == 1: code, status = 0, 'solved'
    log.close(); s = smi.stop(); write('', E.Xb, E.Yb); return finish(code, status, E, best, hit, ts, s)


if __name__ == '__main__': sys.exit(solve(options(sys.argv[1:])))
