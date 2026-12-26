#!/usr/bin/env python3
"""A full Lean certificate in many modules, from the output of verify_primal_mps and verify_dual_mps. For LPs with an optimal value interval.

usage: excert_shard.py --primal-json F --dual-json F --out DIR [--split N] [--jobs N] [--bin DIR] [--result F] [--dump-primal F --dump-dual F]

The statement is the one of excert_lean.py: `Cert.certified` about `Excert.LP.Feasible` and `Excert.LP.obj` of `Excert.Model.toLP Cert.M`, with
the library text of excert/lean/ExcertCore.lean. Two things are different:

  modules        DIR holds one module for each part of the data and of the proof. Lean checks them at the same time (check_shards.py).
  denominators   each segment of the plan and of the prices has a denominator of its own, and each block of the tests takes a common multiple of the
                 denominators that it meets. ExcertShard.lean proves that such tests are enough.

Modules, in the order of the imports:
  ExcertCore, ExcertShard     the libraries
  Rows*, Cols*, Plan*         matrix entries, sides and prices of the rows; costs and bounds of the columns; the plan
  Model                       `Cert.M`, `Cert.lp`, the plan `X` and the table `K` of the entries with the prices of their rows
  PlanRows*, PlanCols*, PriceRows*, PriceCols*       one theorem for each group of a few thousand entries
  Cert                        the final theorems

verify_shards.py compares every number with the MPS text. This program only searches for a good layout, nothing has to trust it."""
import argparse, bisect, glob, hashlib, io, json, math, multiprocessing, os, re, sys, tempfile, time
from fractions import Fraction as F

import numpy as np
import pandas as pd

if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "excert", "py"))
import excert_lean as E
from excert_lean import need, sha256, signed, optional, rat, chunk, width

# Limits of the layout. They change the speed and the memory of the kernel, never a statement.
PLACES = 10             # a chunk holds at most 2^10 entries
SPAN = 64               # rows or columns in a block
WIDE = 1 << 15          # bits of all lanes of a block
GROUP = 8192            # entries in a theorem
LINES = 1024            # rows in a theorem
COLUMNS = 4096          # columns in a theorem
INNER = 5               # a group of rows has at most 2^5 chunks, or as many as its longest row needs
PIECE = 6               # a piece has at most 2^6 groups
PIECES = 60             # a small model has smaller pieces, and about this number of them
SEGMENTS = 15           # the plan has about 2^15 segments
MODULE = 60.0           # at most about so many seconds of work in a module of the proof, by the estimate below
COST = dict(entry=4e-5, hit=3e-5, side=4e-5, column=3e-5, price=9e-5, pay=5e-5)    # seconds of the kernel for one item, measured on one host
HEAD = "namespace Cert\nopen Excert\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n"
TAIL = "\nend Cert\n"
G = None                # the state that the workers inherit


def log(*a): print(f"[{time.time() - T0:7.1f} s]", *a, file=sys.stderr, flush=True)
T0 = time.time()


# ------------------------------------------------------------------ input

class Model:
    """the LP of a canonical dump, with the entries as arrays"""

    def __init__(self, path):
        b = open(path, "rb").read(); need(b.startswith(b"excert-model 1\ndialect ") and b.endswith(b"\nend\n"), f"{path}: not a whole model dump")
        k = b.index(b"\n", 15); self.dialect = b[15:k].decode(); need(not b.startswith(b"\nsubset", k), "a part of a model")
        r = b.find(b"\nr ", k); c = b.find(b"\nb ", max(r, k)); o = b.rfind(b"\no ")
        need(0 < r < c < o, "a model without rows or columns")
        tail = dict(l.split(" ", 1) for l in b[o + 1:-5].decode().split("\n")); self.offset, self.sense, self.dims = tail["o"], tail["s"], [int(v) for v in tail["n"].split()]
        first = b[k + 1:r + 1]; self.cost = {int(m[1]): m[2].decode() for m in re.finditer(rb"^c (\d+) (\S+)$", first, re.M)}
        if self.cost: first = re.sub(rb"^c .*\n", b"", first, flags=re.M)
        ids, rows, cols, vals = {}, [], [], []        # the text of a coefficient -> its number
        for a in pd.read_csv(io.BytesIO(first), sep=" ", header=None, usecols=[1, 2, 3], dtype={1: np.int32, 2: np.int32, 3: str}, engine="c", na_filter=False, chunksize=1 << 22):
            code, seen = pd.factorize(a[3]); vals.append(np.array([ids.setdefault(str(v), len(ids)) for v in seen], np.int32)[code]); cols.append(a[1].to_numpy()); rows.append(a[2].to_numpy())
        self.col, self.row, self.val, self.text = np.concatenate(cols), np.concatenate(rows), np.concatenate(vals), list(ids); del first, rows, cols, vals
        two = lambda s: pd.read_csv(io.BytesIO(s), sep=" ", header=None, usecols=[1, 2, 3], dtype={1: np.int64, 2: str, 3: str}, engine="c", na_filter=False)
        s, t = two(b[r + 1:c + 1]), two(b[c + 1:o + 1]); m, n, q = self.dims
        need(len(self.col) == q and (s[1].to_numpy() == np.arange(m)).all() and (t[1].to_numpy() == np.arange(n)).all(), "the dump does not hold every row and column")
        self.side, self.box = list(zip(s[2], s[3])), list(zip(t[2], t[3]))


class Vector:
    """a compact witness: sums of two doubles, and exact fractions for some entries"""

    def __init__(self, files):
        self.exact, part = {}, []
        for f in files:
            need(sha256(f["file"]) == f["sha256"], f"{f['file']}: changed after the verifier read it"); name = re.sub(r"\.(gz|bz2|zst)$", "", f["file"]); data = E.Vector.read(f["file"])
            if name.endswith((".delta", ".txt")): self.exact.update((int(i), F(q)) for i, q in (l.split() for l in data.decode().splitlines()))
            else: part.append(np.frombuffer(data, "<f8"))
        self.size = len(part[0]); self.part = []; self.low = np.zeros(self.size, np.int32); self.high = np.full(self.size, -10**6, np.int32)
        for a in part:       # a double is m * 2^e with an odd integer m
            m, e = np.frexp(a); m = (m * 2.0**53).astype(np.int64); z = np.zeros(self.size, np.int32); nz = m != 0
            z[nz] = np.log2((m[nz] & -m[nz]).astype(np.float64)).astype(np.int32); m >>= z; e = e.astype(np.int32) - 53 + z; self.part.append((m, e))
            self.low[nz] = np.minimum(self.low[nz], e[nz]); self.high[nz] = np.maximum(self.high[nz], e[nz] + 53)
        for i, q in self.exact.items(): self.high[i] = max(1, q.numerator.bit_length() - q.denominator.bit_length() + 1) if q else -10**6; self.low[i] = -(q.denominator.bit_length() - 1)
        self.some = self.high > -10**6
        self.keys = sorted(self.exact)

    def segment(self, a, b):
        """entries a to b - 1 as signed integers over their least common denominator"""
        if not self.some[a:b].any(): return 1, None
        over = {i: self.exact[i] for i in self.keys[bisect.bisect_left(self.keys, a):bisect.bisect_left(self.keys, b)]}
        two, odd, parts = 0, 1, [(m[a:b].tolist(), e[a:b].tolist()) for m, e in self.part]
        for i in range(b - a):
            if a + i in over: continue
            for m, e in parts:
                if m[i] and -e[i] > two: two = -e[i]
        for q in over.values(): d = q.denominator; z = (d & -d).bit_length() - 1; two = max(two, z); odd = math.lcm(odd, d >> z)
        den, out = odd << two, []
        for i in range(b - a):
            q = over.get(a + i)
            if q is not None: out.append(q.numerator * (den // q.denominator)); continue
            v = 0
            for m, e in parts:
                if m[i]: v += m[i] << two + e[i]
            out.append(v * odd)
        g = math.gcd(den, *out)
        return den // g, [v // g for v in out]


def bits_of(num): return width(map(signed, num)) if num is not None and any(num) else 0
def segment_text(den, num):
    """`Excert.Seg` of a vector part"""
    if num is None or not any(num): return "Seg.zero"
    w = bits_of(num); return f"⟨nat_lit {w}, nat_lit {den}, nat_lit {chunk([signed(v) for v in num], w):#x}⟩"


# ------------------------------------------------------------------ layout

def cut_blocks(count, bits, base, stop=1 << 62):
    """consecutive lines in blocks: at most SPAN lines, 2^PLACES entries and WIDE bits of lanes. `bits` is an estimate for the scaled numbers of a line.
    No block holds lines on both sides of a multiple of `stop`"""
    out, a, total, most = [], 0, 0, 0
    for k, (n, w) in enumerate(zip(count, bits)):
        top = max(most, w)
        if k > a and (k % stop == 0 or k - a >= SPAN or total + n > 1 << PLACES or 2 * (k - a + 1) * (base + top) > WIDE): out.append((a, k)); a, total, top = k, 0, w
        total += n; most = top
    if len(count) > a: out.append((a, len(count)))
    return out


def cut_groups(blocks, first, most, chunks=None, inner=0):
    """consecutive blocks with at most `most` lines and about GROUP entries. `first[k]` is the number of the first entry of line k"""
    out, a = [], 0
    for k, (i, j) in enumerate(blocks):
        s = blocks[a][0]
        if k > a and (j - s > most or first[j] - first[s] > GROUP or chunks and chunks[k + 1] - chunks[a] > 1 << inner): out.append((a, k)); a = k
    if len(blocks) > a: out.append((a, len(blocks)))
    return out


def scales(d):
    """integers for all numbers, over powers of 10"""
    at, scale = E.at, E.scale; sa, sc = scale(d.text), scale(d.cost.values()); ss, sb = scale({t for v in d.side for t in v}), scale({t for v in d.box for t in v})
    d.da, d.dc, d.ds, d.db = 10**sa, 10**sc, 10**ss, 10**sb; d.off = F(at(d.offset, scale([d.offset])), 10**scale([d.offset]))
    d.value = [at(t, sa) for t in d.text]; d.field = [signed(v) for v in d.value]; known = {}
    def side(s):
        return lambda t: None if t in ("inf", "-inf") else known.setdefault((t, s), at(t, s))
    f, g = side(ss), side(sb); d.side = [(f(l), f(u)) for l, u in d.side]; d.box = [(g(l), g(u)) for l, u in d.box]; d.cost = {j: at(t, sc) for j, t in d.cost.items()}
    d.wa = width(d.field); d.ws, d.wb = width(optional(v) for r in d.side for v in r), width(optional(v) for r in d.box for v in r); d.wc = width([signed(c) << 2 * d.wb for c in [1, *d.cost.values()]])


class Layout: pass


def layout(d, x, y):
    s = Layout(); s.d, s.x, s.y = d, x, y; m, n, q = d.dims
    key = d.row.astype(np.int64) * n + d.col; order = np.argsort(key, kind="stable"); del key
    s.row, s.col, s.val = d.row[order], d.col[order], d.val[order]; del order; d.row = d.col = d.val = None
    count = np.bincount(s.row, minlength=m); s.row_at = np.concatenate([[0], np.cumsum(count)]).tolist(); columns = np.bincount(s.col, minlength=n); s.col_at = np.concatenate([[0], np.cumsum(columns)]).tolist()
    s.b = max(6, (n - 1).bit_length() - SEGMENTS); s.h = max(1, ((n - 1).bit_length() - s.b + 1) // 2)
    # bits of the scaled numbers of a line, by the largest denominator that it meets
    def wide(v, shift): lo = np.minimum.reduceat(np.where(v.some, v.low, 0), np.arange(0, v.size, 1 << shift)); return np.where(v.some, np.maximum(v.high, 1) - lo[np.arange(v.size) >> shift], 0)
    def lines(bits, first, entries): out = np.zeros(len(first) - 1, np.int64); nz = np.diff(first) > 0; out[nz] = np.maximum.reduceat(bits[entries], np.asarray(first[:-1])[nz]); return out
    base = d.wa + 1 + 8
    s.row_blocks = cut_blocks(count.tolist(), lines(wide(x, s.b), s.row_at, s.col).tolist(), base); s.block_of = np.repeat(np.arange(len(s.row_blocks)), [b - a for a, b in s.row_blocks])
    s.chunk_at = [0]
    for a, b in s.row_blocks: s.chunk_at.append(s.chunk_at[-1] + ((s.row_at[b] - s.row_at[a] + (1 << PLACES) - 1) >> PLACES))
    s.r = max(INNER, max(b - a - 1 for a, b in zip(s.chunk_at, s.chunk_at[1:])).bit_length()); s.row_groups = cut_groups(s.row_blocks, s.row_at, LINES, s.chunk_at, s.r); s.wi = width([max(b - a for a, b in s.row_blocks) - 1]); s.wv = d.wa + s.wi + width([n - 1])
    s.u = max(1, min(PIECE, (max(len(s.row_groups), s.col_at[-1] // GROUP) // PIECES).bit_length())); s.wp = PLACES + s.r + max(1, (len(s.row_groups) - 1).bit_length())
    # the place of every entry, and the entries in column order
    start, group = np.array([s.row_at[a] for a, _ in s.row_blocks], np.int64), np.repeat(np.arange(len(s.row_groups)), [b - a for a, b in s.row_groups])
    lead = np.array([((g << s.r) + s.chunk_at[k] - s.chunk_at[s.row_groups[g][0]]) << PLACES for k, g in enumerate(group.tolist())], np.int64); blk = s.block_of[s.row]
    s.place = lead[blk] + np.arange(q) - start[blk]; s.by_col = np.argsort(s.col, kind="stable"); del blk
    first = np.array([a for a, _ in s.row_blocks]); low = np.minimum.reduceat(np.where(y.some, y.low, 0), first); bits = np.where(y.some, np.maximum(y.high, 1) - low[s.block_of], 0)
    s.col_blocks = cut_blocks(columns.tolist(), lines(bits, s.col_at, s.row[s.by_col]).tolist(), base, 1 << s.b); s.col_groups = cut_groups(s.col_blocks, s.col_at, COLUMNS)
    pieces = lambda g: [(a, min(a + (1 << s.u), len(g))) for a in range(0, len(g), 1 << s.u)]
    s.row_pieces, s.col_pieces, s.plan_pieces = pieces(s.row_groups), pieces(s.col_groups), [(a, min(a + (1 << s.b + s.h), n)) for a in range(0, n, 1 << s.b + s.h)]
    return s


# ------------------------------------------------------------------ workers

def plan_piece(k):
    """segments of the plan. Returns the numerators that are not 0"""
    s = G; a, b = s.plan_pieces[k]; text, num, den = [], {}, []
    for i in range(a, b, 1 << s.b):
        d, v = s.x.segment(i, min(i + (1 << s.b), b)); text.append(segment_text(d, v)); den.append((d, bits_of(v)))
        if v: num.update((i + t, q) for t, q in enumerate(v) if q)
    return f"noncomputable def XL{k} : List Seg := [" + ",\n".join(text) + "]\n", num, den


def price_piece(k):
    s = G; a, b = s.row_pieces[k]; return [s.y.segment(*s.row_blocks[q]) for g in range(a, b) for q in range(*s.row_groups[g])]


def names(p, a, b): return "[" + ", ".join(f"{p}{k}" for k in range(a, b)) + "]"
def bits(n): return n.bit_length()
def common(seen):
    """a multiple L of the denominators of some segments (denominator, width), and bits for every field times L / denominator"""
    L = math.lcm(*(d for d, _ in seen)); return L, max((w + bits(L // d) for d, w in seen), default=0)
def rational(q): return f"({rat(q)})"
DEC = "(by decide +kernel)"


def rows_piece(k):
    """data of the rows, the theorems about the plan in these rows, and the theorems about their prices"""
    s, d = G, G.d; ga, gb = s.row_pieces[k]; data, plan, dual, work, claims = [], [], [], [0.0, 0.0], []; xn, xd, sh = s.xnum, s.xden, s.b
    for g in range(ga, gb):
        ba, bb = s.row_groups[g]; blocks, table, sizes = [], [], []
        for q in range(ba, bb):
            i0, i1 = s.row_blocks[q]; e0, e1 = s.row_at[i0], s.row_at[i1]; cols, vals, rows = s.col[e0:e1].tolist(), s.val[e0:e1].tolist(), (s.row[e0:e1] - i0).tolist()
            f = [((j << s.wi | i) << d.wa) | d.field[v] for i, j, v in zip(rows, cols, vals)]; c0, c1 = s.chunk_at[q], s.chunk_at[q + 1]
            data += [f"noncomputable def e{c0 + t} : Nat := nat_lit {chunk(f[t << PLACES:t + 1 << PLACES], s.wv):#x}\n" for t in range(c1 - c0)]
            data.append(f"noncomputable def s{q} : Seg := {segment_text(s.yden[q], s.ynum[q])}\n"); table += [f"(e{c}, s{q})" for c in range(c0, c1)]
            blocks.append(f"⟨nat_lit {chunk([optional(l) | optional(u) << d.ws for l, u in d.side[i0:i1]], 2 * d.ws):#x}, {names('e', c0, c1)}⟩")
            hit = [j >> sh for j in cols if j in xn]; seen = {xd[c] for c in set(hit)}; L, G_ = common(seen)
            sizes.append(f"⟨nat_lit {L}, nat_lit {G_}, nat_lit {d.wa + G_ + 1 + bits(e1 - e0)}⟩"); work[0] += COST["entry"] * len(cols) + COST["hit"] * len(hit) + COST["side"] * (i1 - i0)
            work[1] += COST["pay"] * (i1 - i0)
        data.append(f"noncomputable def R{g} : RowGroup := {{ rows := [{', '.join(blocks)}] }}\nnoncomputable def T{g} : List (Nat × Seg) := [{', '.join(table)}]\n")
        plan.append(f"theorem pr{g} : RowsOK M X.val eps R{g}.rows :=\n  rowsTest_spec (en := nat_lit {s.eps.numerator}) (ed := nat_lit {s.eps.denominator}) (S := [{', '.join(sizes)}]) (by decide +kernel)\n")
        L = math.lcm(*(s.yden[q] for q in range(ba, bb))); z = n = 0
        for q in range(ba, bb):
            if s.ynum[q] is None: continue
            t = L // s.yden[q]
            for v, (l, u) in zip(s.ynum[q], d.side[s.row_blocks[q][0]:s.row_blocks[q][1]]):
                if v: b = l if v > 0 else u; need(b is not None, "a price at an infinite side"); z += v * b * t; n += abs(v) * t
        c = s.row_at[s.row_blocks[bb - 1][1]] - s.row_at[s.row_blocks[ba][0]]; claims.append((F(z, d.ds * L), F(n, L), c)); 
        dual.append(f"noncomputable def rq{g} : RowClaim := ⟨R{g}.rows, [T{g}], num (nat_lit {signed(z)}) / ((M.ds : Rat) * (nat_lit {L} : Nat)), (nat_lit {n} : Nat) / ((nat_lit {L} : Nat) : Rat), nat_lit {c}⟩\n"
                    f"theorem qr{g} : rq{g}.Holds M (nat_lit {PLACES}) (nat_lit {s.r}) := rowPrices_spec (Y := {names('s', ba, bb)}) (by decide +kernel)\n")
    data.append(f"noncomputable def RL{k} : List RowGroup := {names('R', ga, gb)}\nnoncomputable def TL{k} : List (List (Nat × Seg)) := {names('T', ga, gb)}\n")
    every = lambda p: "⟨" + "".join(f"{p}{g}, " for g in range(ga, gb)) + "trivial⟩"
    plan.append(f"theorem prL{k} : RowsOK M X.val eps (RL{k}.flatMap RowGroup.rows) :=\n  RowsOK.all (L := [{', '.join(f'R{g}.rows' for g in range(ga, gb))}]) {every('pr')} rfl\n")
    v, n, c = (sum(q[t] for q in claims) for t in range(3))
    dual.append(f"noncomputable def rqL{k} : RowClaim := ⟨RL{k}.flatMap RowGroup.rows, TL{k}, {rat(v)}, {rat(n)}, nat_lit {c}⟩\n"
                f"theorem qrL{k} : rqL{k}.Holds M (nat_lit {PLACES}) (nat_lit {s.r}) :=\n  RowClaim.all (L := {names('rq', ga, gb)}) {every('qr')} rfl rfl {DEC} {DEC} {DEC}\n")
    return "".join(data), "".join(plan), "".join(dual), work, (v, n, c)


def cols_piece(k):
    """data of the columns, the theorems about the plan in these columns, and the theorems about their reduced costs"""
    s, d = G, G.d; ga, gb = s.col_pieces[k]; data, plan, dual, work, claims, first = [], [], [], [0.0, 0.0], [], s.col_blocks[s.col_groups[ga][0]][0]; xn, xd, sh = s.xnum, s.xden, s.b
    for g in range(ga, gb):
        ba, bb = s.col_groups[g]; j0, j1 = s.col_blocks[ba][0], s.col_blocks[bb - 1][1]; recs, order, sizes, value, count = [], [], [], F(0), s.col_at[j1] - s.col_at[j0]
        for q in range(ba, bb):
            a, b = s.col_blocks[q]; e0, e1 = s.col_at[a], s.col_at[b]; at = s.by_col[e0:e1]; box, cost = d.box[a:b], [d.cost.get(j, 0) for j in range(a, b)]
            recs.append(f"nat_lit {chunk([optional(l) | optional(u) << d.wb | signed(c) << 2 * d.wb for (l, u), c in zip(box, cost)], d.wc):#x}")
            cj = s.col[at].tolist(); keys = [(j - a << s.wp) + p for j, p in zip(cj, s.place[at].tolist())]; steps = [k - l - 1 for k, l in zip(keys, [-1] + keys)]; D = max(1, bits(max(steps, default=0)))
            order.append("[" + ", ".join(f"nat_lit {chunk(steps[t:t + (1 << PLACES)], D):#x}" for t in range(0, len(steps), 1 << PLACES)) + "]")
            hit = [(j - a, d.value[v], s.ynum[u][i - s.row_blocks[u][0]], u) for j, i, v, u in zip(cj, s.row[at].tolist(), s.val[at].tolist(), s.block_of[s.row[at]].tolist()) if s.ynum[u] is not None]
            hit = [t for t in hit if t[2]]; seen = {(s.yden[t[3]], s.ywide[t[3]]) for t in hit}; L = common(seen)[0]; L *= d.dc // math.gcd(d.dc, L * d.da); K = L * d.da // d.dc; top = max((w + bits(L // q) for q, w in seen), default=0)
            red, pay = [c * K for c in cost], 0
            for j, v, n, u in hit: red[j] -= v * n * (L // s.yden[u])
            for r, (l, u) in zip(red, box):
                if r: v = l if r > 0 else u; need(v is not None, "a reduced cost at an infinite bound"); pay += r * v
            value += F(pay, L); sizes.append(f"⟨nat_lit {L}, nat_lit {top}, nat_lit {max(d.wa + top + 1 + bits(e1 - e0), d.wc + bits(K))}, nat_lit {D}, nat_lit {K}⟩")
            work[1] += COST["price"] * (e1 - e0) + COST["pay"] * (b - a)
        data.append(f"noncomputable def C{g} : ColGroup := {{ first := nat_lit {j0}, cols := [{', '.join(recs)}] }}\n")
        paid = [j for j in range(j0, j1) if j in xn and j in d.cost]; L, w = common({xd[j >> sh] for j in paid}); cost = sum(d.cost[j] * xn[j] * (L // xd[j >> sh][0]) for j in paid); work[0] += COST["column"] * (j1 - j0)
        ends = f"nat_lit {j0}, nat_lit {j1}"
        plan.append(f"noncomputable def cp{g} : CostClaim := ⟨C{g}.cols, {ends}, num (nat_lit {signed(cost)}) / ((nat_lit {L} : Nat) : Rat)⟩\n"
                    f"theorem pc{g} : cp{g}.Holds M X.val := colsTest_spec (W := nat_lit {d.wc + w + 1 + bits(j1 - j0)}) (G := nat_lit {w}) {DEC}\n")
        dual.append(f"noncomputable def O{g} : List (List Nat) := [{', '.join(order)}]\nnoncomputable def cq{g} : ColClaim := ⟨C{g}.cols, {ends}, {rat(value)} / (M.db : Rat), nat_lit {count}⟩\n"
                    f"theorem qc{g} : cq{g}.Holds M K := colPrices_spec (O := O{g}) (S := [{', '.join(sizes)}]) {DEC}\n"); claims.append((F(cost, L), value / d.db, count))
    data.append(f"noncomputable def CL{k} : List ColGroup := {names('C', ga, gb)}\n"); c, z, count = (sum(q[t] for q in claims) for t in range(3)); ends = f"nat_lit {first}, nat_lit {j1}"; every = lambda p: "⟨" + "".join(f"{p}{g}, " for g in range(ga, gb)) + "trivial⟩"
    plan.append(f"noncomputable def cpL{k} : CostClaim := ⟨CL{k}.flatMap ColGroup.cols, {ends}, {rat(c)}⟩\ntheorem pcL{k} : cpL{k}.Holds M X.val :=\n  CostClaim.all (L := {names('cp', ga, gb)}) {every('pc')} {DEC} rfl {DEC}\n")
    dual.append(f"noncomputable def cqL{k} : ColClaim := ⟨CL{k}.flatMap ColGroup.cols, {ends}, {rat(z)}, nat_lit {count}⟩\ntheorem qcL{k} : cqL{k}.Holds M K :=\n  ColClaim.all (L := {names('cq', ga, gb)}) {every('qc')} {DEC} rfl {DEC} {DEC}\n")
    return "".join(data), "".join(plan), "".join(dual), work, (c, z, count, j1)


# ------------------------------------------------------------------ modules

def modules(out, name, imports, parts, sizes, limit):
    """writes consecutive parts into modules with a sum of the sizes near `limit`. Returns the names"""
    done, rows, total = [], [], 0.0
    for k, (t, w) in enumerate(zip(parts, sizes)):
        if rows and total + w > limit: write(out, f"{name}{len(done):03d}", imports, rows); done.append(f"{name}{len(done):03d}"); rows, total = [], 0.0
        rows.append(t); total += w
    if rows: write(out, f"{name}{len(done):03d}", imports, rows); done.append(f"{name}{len(done):03d}")
    return done


def write(out, name, imports, parts, head=""):
    t = head + "".join(f"import {i}\n" for i in imports) + "\n" + HEAD + "".join(parts) + TAIL
    need(not E.FORBIDDEN.search(t), "internal error: a forbidden word is in the certificate")
    with open(os.path.join(out, name + ".lean"), "w", encoding="utf-8") as f: f.write(t)


def fork(f, n, jobs, state):
    global G; G = state
    with multiprocessing.get_context("fork").Pool(min(jobs, n)) as p: yield from p.imap(f, range(n))


def libraries(out):
    core = "import Init\n\n" + E.library(["base", "packed"]) + "\n"; shard = open(os.path.join(HERE, "ExcertShard.lean")).read()
    for n, t in (("ExcertCore", core), ("ExcertShard", shard)):
        with open(os.path.join(out, n + ".lean"), "w", encoding="utf-8") as f: f.write(t)


def model_text(s):
    d, r, c, x = s.d, len(s.row_pieces), len(s.col_pieces), len(s.plan_pieces)
    return f"""noncomputable def rowGroups : List RowGroup := List.flatten {names('RL', 0, r)}
noncomputable def colGroups : List ColGroup := List.flatten {names('CL', 0, c)}

noncomputable def M : Model where
  wa := nat_lit {d.wa}
  wi := nat_lit {s.wi}
  wv := nat_lit {s.wv}
  ws := nat_lit {d.ws}
  wb := nat_lit {d.wb}
  wc := nat_lit {d.wc}
  da := nat_lit {d.da}
  dc := nat_lit {d.dc}
  ds := nat_lit {d.ds}
  db := nat_lit {d.db}
  off := {rat(d.off)}
  rows := rowGroups.flatMap RowGroup.rows
  cols := colGroups.flatMap ColGroup.cols
/-- The LP of these modules. -/
noncomputable def lp : LP := M.toLP
/-- The plan. -/
noncomputable def X : Plan := {{ b := nat_lit {s.b}, h := nat_lit {s.h}, tab := {names('XL', 0, x)} }}
/-- Every chunk of entries with the prices of its rows. -/
noncomputable def K : Table := {{ u := nat_lit {s.u}, r := nat_lit {s.r}, s := nat_lit {PLACES}, wp := nat_lit {s.wp}, tab := {names('TL', 0, r)} }}
/-- The widening of the row sides. -/
def eps : Rat := (({s.eps.numerator} : Nat) : Rat) / (({s.eps.denominator} : Nat) : Rat)
"""


def final_text(s, rows, cols, pj, dj):
    """the theorems of the root module. The sums of the pieces must be the numbers of the verifiers"""
    d, w, exact = s.d, dj["prices"], E.exact; r, c = names("RL", 0, len(rows)), names("CL", 0, len(cols)); every = lambda p, n: "⟨" + "".join(f"{p}{k}, " for k in range(n)) + "trivial⟩"
    P, D0, n1, D = exact(pj["plan"]["P"]), exact(w["D0"]), exact(w["norm1"]), exact(w["D_eps"]); v, n, count = (sum(q[t] for q in rows) for t in range(3)); cost, z = sum(q[0] for q in cols), sum(q[1] for q in cols)
    need((d.off + cost / d.dc, d.off + v + z / d.da, n, D0 - s.eps * n1) == (P, D0, n1, D), "internal error: the sums of the groups are not the numbers of the verifiers"); end = cols[-1][3]
    t = f"""def P : Rat := {rat(P)}
theorem plan_rows : RowsOK M X.val eps M.rows :=
  RowsOK.all (L := {r}.map fun G => G.flatMap RowGroup.rows) {every('prL', len(rows))} (flatMap_pieces RowGroup.rows {r})
theorem plan_cols : ColsOK M X.val (nat_lit 0) (nat_lit {end}) M.cols {rational(cost)} :=
  CostClaim.all (L := {names('cpL', 0, len(cols))}) {every('pcL', len(cols))} {DEC} (flatMap_pieces ColGroup.cols {c}) {DEC}
theorem cost_eq : M.off + {rational(cost)} / (M.dc : Rat) = P := by decide +kernel
theorem plan_ok : lp.Feasible eps X.val ∧ lp.obj X.val = P := cost_eq ▸ plan_of plan_rows plan_cols
theorem price_rows : RowPiece M K.s K.r M.rows K.tab.flatten {rational(v)} {rational(n)} (nat_lit {count}) :=
  RowClaim.all (L := {names('rqL', 0, len(rows))}) {every('qrL', len(rows))} (flatMap_pieces RowGroup.rows {r}) rfl {DEC} {DEC} {DEC}
theorem price_cols : ColPiece M K (nat_lit 0) (nat_lit {end}) M.cols {rational(z)} (nat_lit {count}) :=
  ColClaim.all (L := {names('cqL', 0, len(cols))}) {every('qcL', len(cols))} {DEC} (flatMap_pieces ColGroup.cols {c}) {DEC} {DEC}
/-- The dual value of the prices, and the sum of their absolute values. -/
def D0 : Rat := {rat(D0)}
def norm1 : Rat := {rat(n1)}
theorem dual_eq : M.off + {rational(v)} + {rational(z)} / (M.da : Rat) = D0 := by decide +kernel
/-- A lower bound for every widening `e`. -/
theorem lower (e : Rat) (z : Nat → Rat) (h : lp.Feasible e z) : D0 - e * norm1 ≤ lp.obj z :=
  dual_eq ▸ lower_of (by decide +kernel) (by decide +kernel) price_rows price_cols (by decide +kernel) h
def D : Rat := {rat(D)}
theorem bound_eq : D0 - eps * norm1 = D := by decide +kernel
/-- **D <= OPT(eps) <= P for the LP of these modules.** No hypothesis is open. -/
theorem certified : (∃ z, lp.Feasible eps z ∧ lp.obj z = P) ∧ ∀ z, lp.Feasible eps z → D ≤ lp.obj z :=
  ⟨⟨X.val, plan_ok⟩, fun z h => bound_eq ▸ lower eps z h⟩
#print axioms certified
"""
    if d.sense == "max": t += """/-- The MPS file maximizes. Its objective is the negative of `lp.obj`. -/
theorem certified_max : (∃ z, lp.Feasible eps z ∧ -lp.obj z = -P) ∧ ∀ z, lp.Feasible eps z → -lp.obj z ≤ -D :=
  ⟨⟨X.val, plan_ok.1, by rw [plan_ok.2]⟩, fun z h => Rat.neg_le_neg (certified.2 z h)⟩
#print axioms certified_max
"""
    k, g = E.gap_text(P, D, True); return t + g, {"P": P, "D": D, "k_ppm": k}


def main():
    global G
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for o in ("primal-json", "dual-json", "out"): ap.add_argument("--" + o, required=True)
    for o in ("dump-primal", "dump-dual", "result"): ap.add_argument("--" + o)
    ap.add_argument("--jobs", type=int, default=os.cpu_count()); ap.add_argument("--split", type=int, default=20, help="processes that will check the modules at the same time"); ap.add_argument("--bin", default=os.path.join(ROOT, "excert", "verify", "bin")); a = ap.parse_args()
    pj, dj = E.report(a.primal_json, "verify_primal_mps"), E.report(a.dual_json, "verify_dual_mps"); model, dialect = pj["model"], pj["dialect"]
    for k in ("sha256", "fingerprint", "rows", "cols", "nnz", "sense"): need(model[k] == dj["model"][k], f"the reports disagree on {k}")
    need(dialect == dj["dialect"] and pj["eps"]["exact"] == dj["eps"]["exact"], "the reports use different dialects or widenings"); need(pj["status"] == "PRIMAL_FEASIBLE" and dj["status"] == "LOWER_BOUND", "a verified plan and verified prices are needed")
    with tempfile.TemporaryDirectory(prefix="excert_shard_", dir=os.path.dirname(os.path.abspath(a.out))) as tmp:
        one, two = (a.dump_primal, a.dump_dual) if a.dump_primal else E.make_dumps(model, dialect, a.bin, None, tmp); dump = sha256(one); need(dump == sha256(two), "the dumps of the two verifiers differ"); log("both dumps", dump); d = Model(one)
    need(d.dialect == "dialect " + " ".join(f"{k}={dialect[k]}" for k in ("format", "negup", "dup", "sets", "nrows", "intdef", "inf")) and d.dims == [model["rows"], model["cols"], model["nnz"]] and d.sense == model["sense"], "the dump belongs to another model")
    log("model"); scales(d); w = dj["prices"]["files"]; need(".prices" not in w[0]["file"], "prices from a dictionary file"); s = layout(d, Vector(pj["plan"]["files"]), Vector(w)); s.eps = E.exact(pj["eps"])
    log(f"layout: {len(s.row_blocks)} blocks and {len(s.row_groups)} groups of rows, {len(s.col_blocks)} blocks and {len(s.col_groups)} groups of columns, plan in segments of {1 << s.b}")
    os.makedirs(a.out, exist_ok=True)
    for f in glob.glob(os.path.join(a.out, "*.lean")): os.unlink(f)
    libraries(a.out); s.xnum, s.xden, plan = {}, [], []
    for t, num, den in fork(plan_piece, len(s.plan_pieces), a.jobs, s): plan.append(t); s.xnum.update(num); s.xden += den
    s.yden, s.ynum = [], []
    for part in fork(price_piece, len(s.row_pieces), a.jobs, s):
        for den, num in part: s.yden.append(den); s.ynum.append(num if num is not None and any(num) else None)
    s.yden = [1 if n is None else q for q, n in zip(s.yden, s.ynum)]; s.ywide = [bits_of(n) for n in s.ynum]; log("plan and prices")
    total = d.dims[2] * (COST["entry"] + COST["hit"] + COST["price"]) + d.dims[0] * (COST["side"] + COST["pay"]) + d.dims[1] * (COST["column"] + COST["pay"]); limit = min(MODULE, max(3.0, total / (4 * a.split)))
    lib, big = ["ExcertShard"], 12e6; data = modules(a.out, "Plan", lib, plan, map(len, plan), big); proof = {}; claims = {}
    for f, n, kind, names_ in ((rows_piece, len(s.row_pieces), "Rows", ("PlanRows", "PriceRows")), (cols_piece, len(s.col_pieces), "Cols", ("PlanCols", "PriceCols"))):
        streams = [Stream(a.out, kind, lib, big), Stream(a.out, names_[0], ["Model"], limit), Stream(a.out, names_[1], ["Model"], limit)]; claims[kind] = []
        for t, p, q, work, claim in fork(f, n, a.jobs, s): claims[kind].append(claim); streams[0].add(t, len(t)); streams[1].add(p, work[0]); streams[2].add(q, work[1])
        data += streams[0].close(); proof[names_[0]], proof[names_[1]] = streams[1].close(), streams[2].close(); log(kind)
    write(a.out, "Model", data, [model_text(s)]); body, values = final_text(s, claims["Rows"], claims["Cols"], pj, dj); order = [m for k in ("PlanRows", "PlanCols", "PriceRows", "PriceCols") for m in proof[k]]
    head = [f"Exact LP certificate for {os.path.basename(model['file'])}", f"model_sha256 {model['sha256']}", f"canonical_dump_sha256 {dump}", f"{model['rows']} rows, {model['cols']} columns, {model['nnz']} entries, objective sense {model['sense']}, fingerprint {model['fingerprint']}",
            d.dialect, "The LP is packed into numbers in the modules Rows* and Cols*. `Excert.Model.toLP` says what they mean. verify_shards.py reads the MPS text and", "all modules and compares every number."]
    write(a.out, "Cert", order, [body], "/- " + "\n".join(head) + "\n   Written by excert_shard.py. -/\n")
    files = sorted(glob.glob(os.path.join(a.out, "*.lean"))); size = sum(map(os.path.getsize, files))
    info = dict(kind="OPTIMAL", model=dict(file=model["file"], sha256=model["sha256"], fingerprint=model["fingerprint"]), dialect=dialect, entries=model["nnz"], rows=model["rows"], cols=model["cols"], canonical_dump_sha256=dump, eps=str(s.eps), claims={k: str(v) for k, v in values.items()},
                stages=[["ExcertCore"], ["ExcertShard"], data, ["Model"], order, ["Cert"]], groups=len(s.row_groups) + len(s.col_groups), blocks=[len(s.row_blocks), len(s.col_blocks)], bytes=size, largest=max(map(os.path.getsize, files)), files=len(files), emitter_seconds=round(time.time() - T0, 1))
    json.dump(info, open(a.result or os.path.join(a.out, "shards.json"), "w"), indent=1); log(f"{len(files)} modules, {size} bytes"); return 0


class Stream:
    """like `modules`, for parts that arrive one after the other"""

    def __init__(self, out, name, imports, limit): self.out, self.name, self.imports, self.limit, self.done, self.rows, self.total = out, name, imports, limit, [], [], 0.0

    def add(self, t, w):
        if self.rows and self.total + w > self.limit: self.flush()
        self.rows.append(t); self.total += w

    def flush(self): n = f"{self.name}{len(self.done):03d}"; write(self.out, n, self.imports, self.rows); self.done.append(n); self.rows, self.total = [], 0.0

    def close(self):
        if self.rows: self.flush()
        return self.done


if __name__ == "__main__":
    try: sys.exit(main())
    except (E.Refused, OSError, KeyError, ValueError) as e: print(f"REFUSED: {type(e).__name__}: {e}", file=sys.stderr); sys.exit(2)
