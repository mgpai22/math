#!/usr/bin/env python3
"""Lean 4.36.0 certificates from the output of verify_primal_mps and verify_dual_mps.

usage: excert_lean.py --out FILE.lean [--primal-json F] [--dual-json F] [--dump-primal F --dump-dual F]
                      [--lean auto|full|infeasible|unbounded|endpoints] [--max-nnz N] [--no-run] [--result F] [--bin DIR]

  full        optimal value interval. The LP, the plan and the prices are in the file. No hypothesis is open.
  infeasible  Farkas proof. Only the rows with a nonzero multiplier and the columns that they touch are in the file.
  unbounded   plan and recession ray. The LP is in the file.
  endpoints   only the verified numbers are in the file. What the GMP programs checked is a hypothesis of the theorems.
  auto        by the verified status, and `endpoints` if more than --max-nnz entries would have to be in the file.

The emitter accepts only JSON files with "valid": true for one model, one dialect and one fingerprint. It hashes every witness
file again. For every mode except `endpoints` it needs the canonical dump of BOTH verifiers, compares them byte by byte, and
writes the LP data from the dump. Without --dump-primal and --dump-dual it runs both verifiers (--bin) to make the dumps.

The header of such a file holds the SHA-256 of the model file and of the canonical dump. ../verify/verify_lean_binding.py then
compares every number of the file with the MPS text and recomputes both digests.

After the Lean run the file is accepted only if the exit code is 0, `#print axioms` names nothing except propext,
Classical.choice and Quot.sound, and the comparison with the MPS text found no difference."""
import argparse, hashlib, json, math, os, re, shutil, subprocess, sys, tempfile, time
from array import array
from fractions import Fraction as F

if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
def lean_program():
    """Use LEAN if set, otherwise look for Lean on PATH."""
    return os.environ.get("LEAN") or shutil.which("lean")


LEAN = lean_program()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b")
P61 = 2**61 - 1


class Refused(Exception):
    pass


def need(ok, why):
    if not ok: raise Refused(why)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 20): h.update(b)
    return h.hexdigest()


# ------------------------------------------------------------------ input

def report(path, program):
    r = json.load(open(path))
    need(r.get("program") == program, f"{path}: not written by {program}")
    need(r.get("valid") is True, f"{path}: the verifier did not accept the witness (status {r.get('status')})")
    return r


def exact(v): return F(v["exact"])


class Vector:
    """entries of a compact witness as exact rationals, sparse"""

    def __init__(self, files):
        self.value = {}
        base = tail = None
        for f in files:
            need(sha256(f["file"]) == f["sha256"], f"{f['file']}: changed after the verifier read it")
            if "exact" in f: continue
        for f in files:
            name = re.sub(r"\.(gz|bz2|zst)$", "", f["file"])
            data = self.read(f["file"])
            if name.endswith(".delta") or name.endswith(".txt"):
                for line in data.decode().splitlines():
                    i, q = line.split()
                    self.value[int(i)] = F(q)
            elif base is None: base = self.doubles(data)
            else: tail = self.doubles(data)
        need(base is not None, "no .f64 file in the report")
        self.size = len(base)
        for i in range(self.size):
            if i in self.value: continue
            if base[i] or (tail and tail[i]): self.value[i] = F(base[i]) + (F(tail[i]) if tail else 0)
        self.value = {i: q for i, q in sorted(self.value.items()) if q}

    @staticmethod
    def read(path):
        tool = {".gz": "gzip", ".bz2": "bzip2", ".zst": "zstd"}.get(os.path.splitext(path)[1])
        return subprocess.run([tool, "-dc", path], check=True, capture_output=True).stdout if tool else open(path, "rb").read()

    @staticmethod
    def doubles(data):
        a = array("d")
        a.frombytes(data)
        if sys.byteorder == "big": a.byteswap()
        return a


def dictionary(path, digest):
    """prices of a dictionary file, sparse"""
    need(sha256(path) == digest, f"{path}: changed after the verifier read it")
    price, out = [], {}
    p = subprocess.Popen(["gzip", "-dc", path] if path.endswith(".gz") else ["cat", path], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        t = line.split()
        if t[0] == "P": price.append(t[2])
        else: out[int(t[1])] = F(price[int(t[2])])
    need(p.wait() == 0, f"{path}: cannot be read")
    v = Vector.__new__(Vector)
    v.value = {i: q for i, q in sorted(out.items()) if q}
    return v


def decimal(t):
    """canonical decimal text -> (mantissa, exponent)"""
    m, _, k = t.partition("e")
    return int(m), int(k or 0)


class Dump:
    """one canonical dump: entries [(row, col, text)], sides and bounds by index in the file"""

    def __init__(self, path):
        self.entry, self.cost, self.row, self.col, self.subset = [], {}, {}, {}, False
        lines = iter(open(path))
        need(next(lines) == "excert-model 1\n", f"{path}: not a model dump")
        self.dialect = next(lines).rstrip("\n")
        last = None
        for line in lines:
            t = line.split()
            k = last = t[0]
            if k == "a": self.entry.append((int(t[2]), int(t[1]), t[3]))
            elif k == "c": self.cost[int(t[1])] = t[2]
            elif k == "r": self.row[int(t[1])] = (t[2], t[3])
            elif k == "b": self.col[int(t[1])] = (t[2], t[3])
            elif k == "o": self.offset = t[1]
            elif k == "s": self.sense = t[1]
            elif k == "n": self.dims = [int(v) for v in t[1:]]
            elif k == "subset": self.subset = True
        need(last == "end", f"{path}: truncated")

    def restrict(self, rows):
        """the rows of a Farkas ray, without costs"""
        d = Dump.__new__(Dump)
        keep = set(rows)
        need(keep <= set(self.row), "the dump does not hold every row of the ray")
        d.entry = [e for e in self.entry if e[0] in keep]
        d.row = {i: self.row[i] for i in sorted(keep)}
        d.col = {j: self.col[j] for j in sorted({e[1] for e in d.entry})}
        d.cost, d.offset, d.sense, d.dims, d.dialect, d.subset = {}, "0", self.sense, self.dims, self.dialect, True
        return d

    def fingerprint(self):
        """SPEC.md, section 6"""
        M = 2**64 - 1

        def mix(v):
            v = (v + 0x9e3779b97f4a7c15) & M
            v = ((v ^ (v >> 30)) * 0xbf58476d1ce4e5b9) & M
            v = ((v ^ (v >> 27)) * 0x94d049bb133111eb) & M
            return v ^ (v >> 31)

        inv, tags, seen = pow(10, P61 - 2, P61), {t: mix(t) for t in range(32)}, {}

        def value(t):
            if t not in seen: m, k = decimal(t); seen[t] = m * (pow(10, k, P61) if k >= 0 else pow(inv, -k, P61)) % P61
            return seen[t]

        def item(tag, i, j, t):
            if t in ("inf", "-inf"): tag, v = tag + 16, 1
            else: v = value(t)
            return mix(mix(tags[tag] ^ i) ^ j) % P61 * v

        s = sum(item(1, i, j, t) for i, j, t in self.entry) + sum(item(2, 0, j, t) for j, t in self.cost.items()) + item(7, 0, 0, self.offset)
        s += sum(item(3, i, 0, a) + item(4, i, 0, b) for i, (a, b) in self.row.items()) + sum(item(5, 0, j, a) + item(6, 0, j, b) for j, (a, b) in self.col.items())
        return f"{s % P61:016x}"


# ------------------------------------------------------------------ Lean text

def library(parts):
    """verbatim text of the proof libraries"""
    core = open(os.path.join(HERE, "..", "lean", "ExcertCore.lean")).read()
    general = ""
    for path, first, last in (("LPCore.lean", "/-! ### Division by a positive scalar -/", "end Div"), ("CertTemplate.lean", "section Field", "variable [DecidableLE R]")):
        t = open(os.path.join(ROOT, "lean", path)).read()
        a = t.index(first)
        general += f"-- from lean/{path}\n" + t[a:t.index(last, a)].rstrip() + ("\n\nend Div\n" if last == "end Div" else "\n\nend Field\n")
    out = "namespace GeneralLP\nopen Lean.Grind Std\nuniverse u v w\nvariable {R : Type u} {I : Type v} {J : Type w}\n\n" + general + "\nend GeneralLP\n\n-- from excert/lean/ExcertCore.lean\nnamespace Excert\n"
    for p in parts: out += re.search(rf"^-- PART {p}\n(.*?)^-- PART ", core, re.S | re.M)[1]
    return out + "end Excert\n"


def rat(q): return f"mkRat ({q.numerator}) {q.denominator}" if q.numerator < 0 else f"mkRat {q.numerator} {q.denominator}"
def signed(v): return abs(v) << 1 | (v < 0)
def optional(v): return 0 if v is None else signed(v) << 1 | 1
def width(vs): return max((v.bit_length() for v in vs), default=0) or 1
def scale(texts): return max([0] + [-decimal(t)[1] for t in texts if t not in ("inf", "-inf")])
def at(t, s): m, k = decimal(t); return m * 10**(k + s)


# Limits of the layout. They change only the speed and the memory of the kernel, never a statement.
PLACES = 10                # a chunk of entries holds at most 2^10
SPAN = 256                 # rows or columns in one block
WIDE = 1 << 15             # bits of a number that every entry of its block shifts: lanes, prices, a chunk of the plan
GROUP = 8192               # entries in one theorem
LINES = 1024               # rows or columns in one theorem


def chunk(vs, w):
    """fields of w bits above a count of 16 bits. A chunk of zeros keeps its count"""
    return int("".join(format(v, f"0{w}b") for v in reversed(vs)) or "0", 2) << 16 | len(vs)


def names(prefix, a, b): return "[" + ", ".join(f"{prefix}{k}" for k in range(a, b)) + "]"


def cut(sizes, span, most):
    """consecutive items in blocks of at most `span` items and `most` entries. A larger item gets a block of its own"""
    out, a, total = [], 0, 0
    for k, n in enumerate(sizes):
        if k > a and (k - a >= span or total + n > most): out.append((a, k)); a, total = k, 0
        total += n
    if len(sizes) > a: out.append((a, len(sizes)))
    return out


class Packed:
    """the LP of a dump as numbers for `Excert.Model`, cut into groups"""

    def __init__(self, d, plans=(), price=None):
        """`plans`: vectors on columns. `price`: vector on rows. Their widths limit the size of a block"""
        self.rows, self.cols = sorted(d.row), sorted(d.col)
        ri, ci = {i: k for k, i in enumerate(self.rows)}, {j: k for k, j in enumerate(self.cols)}
        sa, sc = scale({t for _, _, t in d.entry}), scale(d.cost.values())
        ss, sb = scale({t for v in d.row.values() for t in v}), scale({t for v in d.col.values() for t in v})
        self.da, self.dc, self.ds, self.db = 10**sa, 10**sc, 10**ss, 10**sb
        self.off = F(at(d.offset, scale([d.offset])), 10**scale([d.offset]))
        value = {t: at(t, sa) for t in {t for _, _, t in d.entry}}
        self.entry = e = sorted((ri[i], ci[j], value[t]) for i, j, t in d.entry)
        self.wa = width(signed(v) for v in value.values())
        self.side = [tuple(None if t in ("inf", "-inf") else at(t, ss) for t in d.row[i]) for i in self.rows]
        self.box = [tuple(None if t in ("inf", "-inf") else at(t, sb) for t in d.col[j]) for j in self.cols]
        self.cost = [at(d.cost.get(j, "0"), sc) for j in self.cols]
        self.ws, self.wb = width(optional(v) for r in self.side for v in r), width(optional(v) for r in self.box for v in r)
        self.wc = width(signed(c) << 2 * self.wb for c in self.cost + [1])
        # vectors: numerators over one denominator, as signed fields
        self.x = [Column(self, v) for v in plans]
        self.y = Prices(self, *price) if price else None
        row_n, col_n = [0] * len(self.rows), [0] * len(self.cols)
        for i, j, _ in e: row_n[i] += 1; col_n[j] += 1
        most = max(row_n + col_n + [1 << PLACES])
        lane = 2 * (self.wa + max([v.w for v in self.x] + [0]) + most.bit_length())
        span = max(1, min(SPAN, WIDE // lane, WIDE // (self.y.w if self.y else 1)))
        self.row_blocks = cut(row_n, span, 1 << PLACES)
        self.wi = width([max((b - a for a, b in self.row_blocks), default=1) - 1])
        self.wv = self.wa + self.wi + width([len(self.cols) - 1 if self.cols else 0])
        self.blocks, self.chunks, place, s = [], [], [], 0      # block: (first row, end, first chunk, end)
        for a, b in self.row_blocks:
            n = sum(row_n[a:b]); c = len(self.chunks)
            fields = [((j << self.wi | i - a) << self.wa) | signed(v) for i, j, v in e[s:s + n]]
            for q in range(0, n, 1 << PLACES):
                place.extend((len(self.chunks) << PLACES) + t for t in range(min(n - q, 1 << PLACES)))
                self.chunks.append(chunk(fields[q:q + (1 << PLACES)], self.wv))
            self.blocks.append((a, b, c, len(self.chunks))); s += n
        self.W = self.wa + max([v.w for v in self.x] + [1]) + max((sum(row_n[a:b]) for a, b in self.row_blocks), default=1).bit_length()
        lane = 2 * (self.wa + (self.y.w if self.y else 1) + most.bit_length())
        self.col_blocks = cut(col_n, max(1, min(SPAN, WIDE // lane)), 1 << PLACES)
        self.row_groups = self.group([(b - a, sum(row_n[a:b])) for a, b in self.row_blocks])
        self.col_groups = self.group([(b - a, sum(col_n[a:b])) for a, b in self.col_blocks])
        self.row_n, self.col_n = row_n, col_n
        if self.y: self.y.finish(self, place)
        whole = self.rows == list(range(d.dims[0])) and self.cols == list(range(d.dims[1]))       # else the first rows of a longer model would pass for all of it
        self.index = "" if whole else "/-- Row k and column k of the LP are these rows and columns of the MPS file, counted from 0. -/\n" + "".join(
            f"def {n} : List Nat := [{', '.join(map(str, v))}]\n" for n, v in (("rowIndex", self.rows), ("colIndex", self.cols)))

    @staticmethod
    def group(blocks):
        """consecutive blocks with together at most LINES rows or columns and about GROUP entries"""
        out, a, n, m = [], 0, 0, 0
        for k, (lines, entries) in enumerate(blocks):
            if k > a and (n + lines > LINES or m + entries > GROUP): out.append((a, k)); a, n, m = k, 0, 0
            n += lines; m += entries
        if len(blocks) > a: out.append((a, len(blocks)))
        return out

    def text(self):
        """the definitions of the LP and of the vectors"""
        lit = lambda vs: "[" + ", ".join(f"nat_lit {v:#x}" for v in vs) + "]"
        o = ["-- The matrix entries of a block of rows: (column, row in the block, coefficient) from the top, above a count of 16 bits."]
        o += [f"noncomputable def e{k} : Nat := nat_lit {v:#x}" for k, v in enumerate(self.chunks)]
        if self.y: o += ["-- The prices of a block of rows."] + [f"noncomputable def y{k} : Nat := nat_lit {v:#x}" for k, v in enumerate(self.y.chunks)]
        o.append("-- Groups of rows. A block is ⟨row sides, entries⟩. A row side is (upper, lower) from the top.")
        for k, (a, b) in enumerate(self.row_groups):
            rows = ", ".join(f"⟨nat_lit {chunk([optional(l) | optional(u) << self.ws for l, u in self.side[i:j]], 2 * self.ws):#x}, {names('e', c, f)}⟩" for i, j, c, f in self.blocks[a:b])
            dual = f", prices := {names('y', a, b)}, side := nat_lit {self.y.group_side[k]}, norm := nat_lit {self.y.group_norm[k]}, count := nat_lit {self.y.group_rows[k]}" if self.y else ""
            o.append(f"noncomputable def R{k} : RowGroup := {{ rows := [{rows}]{dual} }}")
        o.append("-- Groups of columns: (cost, upper bound, lower bound) from the top." + (f" `order` holds the places of the entries in column order: chunk times 2^{PLACES} plus number in the chunk." if self.y else ""))
        for k, (a, b) in enumerate(self.col_groups):
            lo, hi = self.col_blocks[a][0], self.col_blocks[b - 1][1]
            cols = [chunk([optional(l) | optional(u) << self.wb | signed(c) << 2 * self.wb for (l, u), c in zip(self.box[i:j], self.cost[i:j])], self.wc) for i, j in self.col_blocks[a:b]]
            s = "".join(f", {n} := nat_lit {signed(sum(self.cost[j] * v.num[j] for j in range(lo, hi)))}" for n, v in zip(("plan", "ray"), self.x))
            if self.y: s += ", order := [" + ", ".join(lit(self.y.order[slice(*self.y.pieces[q])]) for q in range(a, b)) + f"], bound := nat_lit {self.y.group_bound[k]}, count := nat_lit {self.y.group_cols[k]}"
            o.append(f"noncomputable def C{k} : ColGroup := {{ first := nat_lit {lo}, cols := {lit(cols)}{s} }}")
        o += self.lists("R", "RowGroup", "rowGroups", len(self.row_groups)) + self.lists("C", "ColGroup", "colGroups", len(self.col_groups))
        return self.index + "\n".join(o) + f"""
noncomputable def M : Model where
  wa := nat_lit {self.wa}
  wi := nat_lit {self.wi}
  wv := nat_lit {self.wv}
  ws := nat_lit {self.ws}
  wb := nat_lit {self.wb}
  wc := nat_lit {self.wc}
  da := nat_lit {self.da}
  dc := nat_lit {self.dc}
  ds := nat_lit {self.ds}
  db := nat_lit {self.db}
  off := {rat(self.off)}
  rows := rowGroups.flatMap RowGroup.rows
  cols := colGroups.flatMap ColGroup.cols
/-- The LP of this file. -/
noncomputable def lp : LP := M.toLP
""" + "".join(v.text(n) for n, v in zip("XZ", self.x)) + (self.y.text() if self.y else "")

    @staticmethod
    def lists(prefix, kind, name, n):
        """one list of all groups, in pieces of 64"""
        p = range(0, n, 64)
        return [f"noncomputable def {prefix}L{k} : List {kind} := {names(prefix, a, min(a + 64, n))}" for k, a in enumerate(p)] + [f"noncomputable def {name} : List {kind} := List.flatten {names(prefix + 'L', 0, len(p))}"]

    def every(self, name, test, rows):
        """one theorem for each group and the theorem about all of them. `test` is a proposition about a group G"""
        kind, prefix, n = ("RowGroup", "R", len(self.row_groups)) if rows else ("ColGroup", "C", len(self.col_groups))
        T, p = "".join(w.capitalize() for w in name.split("_")), range(0, n, 64)
        return f"abbrev {T} (G : {kind}) : Prop := {test} = true\n" + "".join(f"theorem {name}{k} : {T} {prefix}{k} := by decide +kernel\n" for k in range(n)) + "".join(
            f"theorem {name}L{k} : All {T} {prefix}L{k} := ⟨{', '.join(f'{name}{q}' for q in range(a, min(a + 64, n)))}, trivial⟩\n" for k, a in enumerate(p)) + \
            f"theorem {name} : ∀ G ∈ {'row' if rows else 'col'}Groups, {T} G := All.flat (L := {names(prefix + 'L', 0, len(p))}) ⟨{''.join(f'{name}L{k}, ' for k in range(len(p)))}trivial⟩\n"


class Column:
    """a plan or a ray"""

    def __init__(self, p, v):
        self.den = math.lcm(1, *{q.denominator for q in v.value.values()})
        self.num = [0 if (q := v.value.get(j)) is None else q.numerator * (self.den // q.denominator) for j in p.cols]
        self.w = width(map(signed, self.num))
        self.b = max(0, min(10, (WIDE // self.w).bit_length() - 1))

    def text(self, name):
        z = [signed(v) for v in self.num]
        t = [chunk(z[a:a + (1 << self.b)], self.w) for a in range(0, len(z), 1 << self.b)]
        return f"noncomputable def {name}T : List Nat := [" + ",\n".join(f"nat_lit {v:#x}" for v in t) + f"]\nnoncomputable def {name} : Vec := {{ w := nat_lit {self.w}, b := nat_lit {self.b}, den := nat_lit {self.den}, tab := {name}T }}\n"


class Prices:
    """prices or multipliers, and everything that the kernel needs to check them"""

    def __init__(self, p, v, farkas):
        self.farkas, first = farkas, math.lcm(1, *{q.denominator for q in v.value.values()})
        self.den = first * (1 if farkas else p.dc // math.gcd(p.dc, first * p.da))
        self.k2 = 0 if farkas else self.den * p.da // p.dc
        self.num = [0 if (q := v.value.get(i)) is None else q.numerator * (self.den // q.denominator) for i in p.rows]
        self.w = width(map(signed, self.num))

    def finish(self, p, place):
        self.chunks = [chunk([signed(v) for v in self.num[a:b]], self.w) for a, b in p.row_blocks]
        pay = lambda g, s: 0 if not g else g * s[0 if g > 0 else 1]
        paid = [pay(v, s) for v, s in zip(self.num, p.side)]
        lines = [(p.blocks[a][0], p.blocks[b - 1][1]) for a, b in p.row_groups]
        self.group_side = [signed(sum(paid[a:b])) for a, b in lines]
        self.group_norm = [sum(map(abs, self.num[a:b])) for a, b in lines]
        self.group_rows = [sum(p.row_n[a:b]) for a, b in lines]
        red = [c * self.k2 for c in p.cost]
        for i, j, v in p.entry: red[j] -= v * self.num[i]
        paid = [pay(v, s) for v, s in zip(red, p.box)]
        lines = [(p.col_blocks[a][0], p.col_blocks[b - 1][1]) for a, b in p.col_groups]
        self.group_bound = [signed(sum(paid[a:b])) for a, b in lines]
        self.group_cols = [sum(p.col_n[a:b]) for a, b in lines]
        self.wp = max(1, (len(p.chunks) << PLACES).bit_length())
        by_column = [place[k] for k in sorted(range(len(p.entry)), key=lambda k: p.entry[k][1])]     # the sort is stable
        self.order, self.pieces, s, most = [], [], 0, 1
        for a, b in p.col_blocks:
            n = sum(p.col_n[a:b]); q = len(self.order); most = max(most, n)
            self.order += [chunk(by_column[k:min(k + (1 << PLACES), s + n)], self.wp) for k in range(s, s + n, 1 << PLACES)]
            self.pieces.append((q, len(self.order))); s += n
        self.W = p.wa + self.w + most.bit_length()
        self.zr, self.zc, self.n = (signed(sum(-(v >> 1) if v & 1 else v >> 1 for v in t)) for t in (self.group_side, self.group_bound, [2 * v for v in self.group_norm]))
        self.n >>= 1
        self.table = "[" + ", ".join(f"(e{c}, y{k})" for k, (_, _, c0, c1) in enumerate(p.blocks) for c in range(c0, c1)) + "]"

    def text(self):
        return f"/-- Every chunk of entries with the prices of its rows. -/\nnoncomputable def table : List (Nat × Nat) := {self.table}\nnoncomputable def widths : Widths := {{ wy := nat_lit {self.w}, s := nat_lit {PLACES}, wp := nat_lit {self.wp}, W := nat_lit {self.W} }}\n"


def whole(q, what):
    need(q.denominator == 1, f"internal error: {what} is not a multiple of its unit")
    return q.numerator


def plan_text(p, eps, cost):
    x = p.x[0]
    z, en, ed = signed(whole((cost - p.off) * p.dc * x.den, "the cost")), eps.numerator, eps.denominator
    return f"""/-- The widening of the row sides. -/
def eps : Rat := (({en} : Nat) : Rat) / (({ed} : Nat) : Rat)
{p.every("plan_row", f"allF (rowPlan M X {p.W} (within M.ws (M.ds * {ed}) (M.da * X.den * {ed}) ({en} * M.ds * (M.da * X.den)))) G.rows", True)}{
  p.every("plan_col", "colsPlan M X (within M.wb M.db X.den 0) G.cols G.first G.plan", False)}theorem chain : chained colGroups 0 = true := by decide +kernel
/-- The exact cost of the plan. -/
def P : Rat := {rat(cost)}
theorem cost_eq : M.off + num {z} / ((M.dc : Rat) * X.den) = P := by decide +kernel
theorem plan_ok : lp.Feasible eps X.val ∧ lp.obj X.val = P :=
  cost_eq ▸ Model.plan (W := {p.W}) (en := {en}) (ed := {ed}) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl plan_row plan_col
    chain (by decide +kernel)
"""


def prices_text(p, row_part, column_part, norm):
    """the numbers of the verifier must be the sums of the groups"""
    y = p.y
    need((y.zr, y.zc, y.n) == (signed(whole(row_part * p.ds * y.den, "the row part")), signed(whole(column_part * p.db * y.den * p.da, "the column part")),
                               whole(norm * y.den, "the norm")), "internal error: the sums of the groups are not the numbers of the verifier")
    return p.every("price_row", "G.dual M widths", True) + p.every("price_col", f"G.dual M widths table {y.k2}", False) + f"""theorem table_ok : tableOk widths.s (chunkTable (rowGroups.flatMap RowGroup.pairs)) table = true := by decide +kernel
theorem priced : M.Priced widths {y.den} {y.k2} rowGroups colGroups table {y.zr} {y.zc} {y.n} where
  pos := by decide +kernel
  den := by decide +kernel
  hr := rfl
  hc := rfl
  table := table_ok
  rows := price_row
  side := by decide +kernel
  norm := by decide +kernel
  cols := price_col
  chain := by decide +kernel
  bound := by decide +kernel
  count := by decide +kernel
"""


def ceil9(q): return F(math.ceil(q * 10**9), 10**9)


def gap_text(P, D, plan):
    """(P - D) / N <= k ppm for the numbers P and D of the file, and its consequences"""
    N = D if D > 0 else -P if P < 0 else F(1)
    k = ceil9((P - D) / N * 10**6)
    t = f"""/-- The unit of the relative gap: D when D > 0, -P when P < 0, and 1 otherwise. -/
def N : Rat := {rat(N)}
/-- The relative gap in parts per million, rounded up at 9 decimals. -/
def k : Rat := {rat(k)}
theorem gap_ppm : (P - D) / N ≤ k / 10 ^ 6 :=
  (GeneralLP.rel_gap_iff (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)
#print axioms gap_ppm
"""
    if P == D and plan: t += """/-- The plan is optimal and P is the optimal value. -/
theorem optimal : ∀ z, lp.Feasible eps z → lp.obj X.val ≤ lp.obj z :=
  (GeneralLP.exact_optimal (Feasible := lp.Feasible eps) (cost := lp.obj) (D := D) (P := P) (scale := 1) (by decide +kernel)
    plan_ok.1 (by rw [plan_ok.2]; exact Rat.le_refl) certified.2 (by decide +kernel)).2.2
#print axioms optimal
"""
    elif D > 0 and plan: t += """/-- Every plan costs at least D, and the plan of this file is within k ppm of every plan. -/
theorem interval : D ≤ lp.obj X.val ∧ lp.obj X.val ≤ P ∧ (P - D) / D ≤ k / 10 ^ 6 ∧
    ∀ z, lp.Feasible eps z → (lp.obj X.val - lp.obj z) / lp.obj z ≤ k / 10 ^ 6 :=
  GeneralLP.certified_interval (Feasible := lp.Feasible eps) (cost := lp.obj) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) plan_ok.1 (by rw [plan_ok.2]; exact Rat.le_refl) certified.2 (by decide +kernel)
#print axioms interval
"""
    return k, t


def full(p, sense, eps, pj, dj):
    w, y = dj["prices"], p.y
    P, D0, n1, D = exact(pj["plan"]["P"]), exact(w["D0"]), exact(w["norm1"]), exact(w["D_eps"])
    t = p.text() + plan_text(p, eps, P) + prices_text(p, exact(w["row_part"]), exact(w["column_part"]), n1) + f"""/-- The dual value of the prices, and the sum of their absolute values. -/
def D0 : Rat := {rat(D0)}
def norm1 : Rat := {rat(n1)}
theorem dual_eq : M.off + num {y.zr} / ((M.ds : Rat) * ({y.den} : Nat)) + num {y.zc} / ((M.db : Rat) * ({y.den} : Nat) * M.da) = D0 := by
  decide +kernel
theorem norm_eq : (({y.n} : Nat) : Rat) / (({y.den} : Nat) : Rat) = norm1 := by decide +kernel
/-- A lower bound for every widening `e`. -/
theorem lower (e : Rat) (z : Nat → Rat) (h : lp.Feasible e z) : D0 - e * norm1 ≤ lp.obj z := by
  have := priced.lower (by decide +kernel) h
  rwa [dual_eq, norm_eq] at this
def D : Rat := {rat(D)}
theorem bound_eq : D0 - eps * norm1 = D := by decide +kernel
/-- **D <= OPT(eps) <= P for the LP of this file.** No hypothesis is open. -/
theorem certified : (∃ z, lp.Feasible eps z ∧ lp.obj z = P) ∧ ∀ z, lp.Feasible eps z → D ≤ lp.obj z :=
  ⟨⟨X.val, plan_ok⟩, fun z h => bound_eq ▸ lower eps z h⟩
#print axioms certified
"""
    if sense == "max": t += """/-- The MPS file maximizes. Its objective is the negative of `lp.obj`. -/
theorem certified_max : (∃ z, lp.Feasible eps z ∧ -lp.obj z = -P) ∧ ∀ z, lp.Feasible eps z → -lp.obj z ≤ -D :=
  ⟨⟨X.val, plan_ok.1, by rw [plan_ok.2]⟩, fun z h => Rat.neg_le_neg (certified.2 z h)⟩
#print axioms certified_max
"""
    k, g = gap_text(P, D, True)
    return t + g, {"P": P, "D": D, "k_ppm": k}


def infeasible(p, dj):
    r, y = dj["ray"], p.y
    n1, low, up, eps = (exact(r[k]) for k in ("norm1", "row_lower", "col_upper", "eps_min"))
    return p.text() + prices_text(p, low, -up, n1) + f"""/-- The least widening that the ray leaves open. -/
def epsMin : Rat := {rat(eps)}
theorem eps_eq : (num {y.zr} / M.ds + num {y.zc} / ((M.db : Rat) * M.da)) / (({y.n} : Nat) : Rat) = epsMin := by decide +kernel
/-- **No plan exists while every row side moves outward by less than epsMin.** The LP of this file holds a part of the rows of
the MPS file. More rows only remove plans. -/
theorem infeasible (e : Rat) (h : e < epsMin) (z : Nat → Rat) : ¬lp.Feasible e z :=
  priced.infeasible (by decide +kernel) (by rw [eps_eq]; exact h) z
/-- The LP itself has no plan. -/
theorem infeasible_exact (z : Nat → Rat) : ¬lp.Feasible 0 z := infeasible 0 (by decide +kernel) z
#print axioms infeasible
#print axioms infeasible_exact
""", {"eps_min": eps}


def unbounded(p, sense, eps, pj):
    slope, d = exact(pj["ray"]["slope"]), p.x[1]
    z = signed(whole(slope * p.dc * d.den, "the slope"))
    return p.text() + plan_text(p, eps, exact(pj["plan"]["P"])) + p.every("ray_row", f"allF (rowPlan M Z {p.W} (cone M.ws)) G.rows", True) + p.every(
        "ray_col", "colsPlan M Z (cone M.wb) G.cols G.first G.ray", False) + f"""/-- The cost of the ray. -/
def slope : Rat := {rat(slope)}
theorem slope_eq : num {z} / ((M.dc : Rat) * Z.den) = slope := by decide +kernel
theorem ray_ok : lp.Recession Z.val ∧ ev lp.cost Z.val = slope :=
  slope_eq ▸ Model.ray (W := {p.W}) (by decide +kernel) (by decide +kernel) rfl rfl ray_row ray_col chain (by decide +kernel)
/-- **The cost has no lower bound.** {'The MPS file maximizes, so its objective has no upper bound.' if sense == 'max' else ''} -/
theorem unbounded (B : Rat) : ∃ z, lp.Feasible eps z ∧ lp.obj z < B :=
  LP.unbounded plan_ok.1 ray_ok.1 (by rw [ray_ok.2]; decide +kernel) B
#print axioms unbounded
""", {"slope": slope}


def up18(v): return F(v["up18"])
def down18(v): return F(v["down18"])


def endpoints(kind, eps, pj, dj):
    if kind == "OPTIMAL":
        w = dj["prices"]
        P, D0, n1 = up18(pj["plan"]["P"]), down18(w["D0"]), up18(w["norm1"])
        D = D0 - eps * n1
        k, g = gap_text(P, D, False)
        return f"""/-- Verified by verify_primal_mps, rounded up at 18 decimals. -/
def P : Rat := {rat(P)}
/-- Verified by verify_dual_mps: the dual value rounded down, the norm of the prices rounded up. -/
def D0 : Rat := {rat(D0)}
def norm1 : Rat := {rat(n1)}
/-- The widening of the row sides. -/
def eps : Rat := {rat(eps)}
def D : Rat := {rat(D)}
theorem bound_eq : D0 - eps * norm1 = D := by decide +kernel
{g}/-- `Feasible e` stands for the plans of the MPS model with the row sides moved outward by `e`, `cost` for its objective in
minimization form. `plan` and `upper` are what verify_primal_mps checked, `lower` is what verify_dual_mps checked. -/
theorem endpoints {{X : Type}} {{Feasible : Rat → X → Prop}} {{cost : X → Rat}} {{best : X}}
    (plan : Feasible eps best) (upper : cost best ≤ P) (lower : ∀ e z, Feasible e z → D0 - e * norm1 ≤ cost z) :
    (∃ z, Feasible eps z ∧ cost z ≤ P) ∧ (∀ z, Feasible eps z → D ≤ cost z) ∧
      ∀ z, Feasible eps z → (cost best - cost z) / N ≤ k / 10 ^ 6 := by
  have low : ∀ z, Feasible eps z → D ≤ cost z := fun z h => bound_eq ▸ lower eps z h
  exact ⟨⟨best, plan, upper⟩, low, gap_of_numbers (by decide +kernel) upper low gap_ppm⟩
#print axioms endpoints
""", {"P": P, "D": D, "k_ppm": k}
    if kind == "INFEASIBLE":
        r = dj["ray"]
        low, up, n1 = down18(r["row_lower"]), up18(r["col_upper"]), up18(r["norm1"])
        if low <= up: low, up, n1 = exact(r["row_lower"]), exact(r["col_upper"]), exact(r["norm1"])
        eps = (low - up) / n1
        return f"""/-- Verified by verify_dual_mps --farkas: a lower bound for the priced rows, an upper bound for them over the column bounds, and
the norm of the multipliers. -/
def rowLower : Rat := {rat(low)}
def colUpper : Rat := {rat(up)}
def norm1 : Rat := {rat(n1)}
def epsMin : Rat := {rat(eps)}
theorem eps_eq : epsMin * norm1 = rowLower - colUpper := by decide +kernel
/-- `farkas` is what verify_dual_mps checked for the plans of the MPS model. -/
theorem infeasible {{X : Type}} {{Feasible : Rat → X → Prop}}
    (farkas : ∀ e z, Feasible e z → rowLower - e * norm1 ≤ colUpper) (e : Rat) (h : e < epsMin) (z : X) : ¬Feasible e z :=
  infeasible_of_numbers (by decide +kernel) eps_eq farkas h z
#print axioms infeasible
""", {"eps_min": eps}
    slope = up18(pj["ray"]["slope"])
    if slope >= 0: slope = exact(pj["ray"]["slope"])
    return f"""/-- Verified by verify_primal_mps --unbounded, rounded up at 18 decimals: the cost of the ray. -/
def slope : Rat := {rat(slope)}
def eps : Rat := {rat(eps)}
/-- `plan`, `ray` and `cost` are what verify_primal_mps checked for the MPS model `p`. -/
theorem unbounded {{p : LP}} {{x d : Nat → Rat}} (plan : p.Feasible eps x) (ray : p.Recession d) (cost : ev p.cost d ≤ slope)
    (B : Rat) : ∃ z, p.Feasible eps z ∧ p.obj z < B :=
  LP.unbounded_of_numbers (by decide +kernel) plan ray cost B
#print axioms unbounded
""", {"slope": slope}


# ------------------------------------------------------------------ control

def make_dumps(model, dialect, bin_dir, rows, tmp):
    """both verifiers write the dump. Returns the two paths and the two reports"""
    out = []
    for prog in ("verify_primal_mps", "verify_dual_mps"):
        dump, rep = os.path.join(tmp, prog + ".dump"), os.path.join(tmp, prog + ".json")
        cmd = [os.path.join(bin_dir, prog), model["file"], "--parse-only", "--dump", dump, "--json", rep]
        for k, v in dialect.items(): cmd += ["--dialect", f"{k}={v}"]
        if rows is not None:
            f = os.path.join(tmp, "rows")
            open(f, "w").write("".join(f"{i}\n" for i in rows))
            cmd += ["--dump-rows", f]
        r = subprocess.run(cmd, capture_output=True, text=True)
        need(r.returncode == 0, f"{prog} failed: {r.stderr.strip()}")
        got = json.load(open(rep))["model"]
        need(got["sha256"] == model["sha256"] and got["fingerprint"] == model["fingerprint"], f"{prog}: the model file is not the one of the reports")
        out.append(dump)
    return out


def load_dump(a, b, model, dialect):
    need(sha256(a) == sha256(b) and open(a, "rb").read() == open(b, "rb").read(), "the dumps of the two verifiers differ")
    d = Dump(a)
    line = "dialect " + " ".join(f"{k}={dialect[k]}" for k in ("format", "negup", "dup", "sets", "nrows", "intdef", "inf"))
    need(d.dialect == line, "the dump was made with another dialect")
    need(d.dims == [model["rows"], model["cols"], model["nnz"]] and d.sense == model["sense"], "the dump belongs to another model")
    if not d.subset: need(d.fingerprint() == model["fingerprint"], "the fingerprint of the dump is not the one of the reports")
    return d, sha256(a)


def certificate(args):
    """returns the Lean text and a description"""
    pj = report(args.primal_json, "verify_primal_mps") if args.primal_json else None
    dj = report(args.dual_json, "verify_dual_mps") if args.dual_json else None
    need(pj or dj, "no report given")
    model, dialect = (pj or dj)["model"], (pj or dj)["dialect"]
    if pj and dj:
        for k in ("sha256", "fingerprint", "rows", "cols", "nnz", "sense"): need(pj["model"][k] == dj["model"][k], f"the reports disagree on {k}")
        need(pj["dialect"] == dj["dialect"], "the reports use different dialects")
    if dj and dj["status"] == "INFEASIBLE": kind, eps = "INFEASIBLE", F(0)
    elif pj and pj["status"] == "UNBOUNDED": kind, eps = "UNBOUNDED", exact(pj["eps"])
    else:
        need(pj and dj and pj["status"] == "PRIMAL_FEASIBLE" and dj["status"] == "LOWER_BOUND", "an interval needs a verified plan and verified prices")
        kind, eps = "OPTIMAL", exact(pj["eps"])
        need(exact(dj["eps"]) == eps, "plan and prices were verified for different eps")
    mode = args.lean
    natural = {"OPTIMAL": "full", "INFEASIBLE": "infeasible", "UNBOUNDED": "unbounded"}[kind]
    need(mode in ("auto", "endpoints", natural), f"--lean {mode} does not fit the status {kind}")

    def prices(w): return dictionary(w["files"][0]["file"], w["files"][0]["sha256"]) if ".prices" in w["files"][0]["file"] else Vector(w["files"])
    y = None
    if mode == "auto": mode = "endpoints" if kind != "INFEASIBLE" and model["nnz"] > args.max_nnz else natural
    info = dict(kind=kind, model=dict(file=model["file"], sha256=model["sha256"], fingerprint=model["fingerprint"]), dialect=dialect)
    head = [f"Exact LP certificate for {os.path.basename(model['file'])}", f"SHA-256 {model['sha256']}",
            f"{model['rows']} rows, {model['cols']} columns, {model['nnz']} entries, objective sense {model['sense']}, fingerprint {model['fingerprint']}",
            "dialect " + " ".join(f"{k}={v}" for k, v in dialect.items())]
    if mode != "endpoints":
        with tempfile.TemporaryDirectory(prefix="excert_lean_") as tmp:
            rows = None
            if kind == "INFEASIBLE": y = prices(dj["ray"]); rows = list(y.value)
            a, b = (args.dump_primal, args.dump_dual) if args.dump_primal and args.dump_dual else make_dumps(model, dialect, args.bin, rows, tmp)
            d, dump_digest = load_dump(a, b, model, dialect)
        if rows is not None: d = d.restrict(rows)
        if len(d.entry) > args.max_nnz and args.lean == "auto": mode = "endpoints"
    if mode == "endpoints":
        parts, options = ["base"], ""
        body, claims = endpoints(kind, eps, pj, dj)
        head.insert(0, "ENDPOINTS ONLY: the model is not in this file. What the two GMP verifiers checked appears as hypotheses of the theorems.")
    else:
        parts, options = ["base", "packed"], "set_option maxHeartbeats 0\nset_option Elab.async false\n"
        vector = lambda w: Vector(w["files"])
        p = Packed(d, [vector(pj[k]) for k in ("plan", "ray") if pj and k in pj and mode != "infeasible"], {"full": lambda: (prices(dj["prices"]), False), "infeasible": lambda: (y, True), "unbounded": lambda: None}[mode]())
        body, claims = full(p, d.sense, eps, pj, dj) if mode == "full" else infeasible(p, dj) if mode == "infeasible" else unbounded(p, d.sense, eps, pj)
        head[1:2] = [f"model_sha256 {model['sha256']}", f"canonical_dump_sha256 {dump_digest}" + (" (the rows of this file only)" if d.subset else "")]
        head += ["The LP is packed into numbers. `Excert.Model.toLP` says what they mean. The numbers come from the canonical dump on which both",
                 "GMP verifiers agree byte by byte. excert/verify/verify_lean_binding.py reads the MPS text and this file and compares every number."]
        info.update(entries=len(d.entry), rows=len(d.row), cols=len(d.col), canonical_dump_sha256=dump_digest, groups=len(p.row_groups) + len(p.col_groups))
    title = "\n".join(re.sub(r"[^\x20-\x7e]|/-|-/", "?", h) for h in head)
    text = f"/- {title}\n   Written by excert_lean.py. -/\nimport Init\n\n{library(parts)}\nnamespace Cert\nopen Excert\nset_option maxRecDepth 100000\n{options}\n{body}\nend Cert\n"
    need(not FORBIDDEN.search(text), "internal error: a forbidden word is in the certificate")
    info.update(mode=mode, eps=str(eps), claims={k: str(v) for k, v in claims.items()})
    return text, info


def binding(path, model, dialect):
    """compares every number of a full certificate with the MPS text, by a program that shares no code with this one"""
    choice = [x for k, v in dialect.items() for x in ("--dialect", f"{k}={v}")]
    t = time.time(); r = subprocess.run([sys.executable, os.path.join(HERE, "..", "verify", "verify_lean_binding.py"), model, path, *choice], capture_output=True, text=True)
    return r.returncode == 0, dict(exit=r.returncode, seconds=round(time.time() - t, 2), output=(r.stdout + r.stderr)[-2000:])


def check(path):
    """runs Lean. Returns (accepted, details)"""
    need(LEAN, "no lean program: set LEAN, or put lean on PATH")
    text = open(path).read()
    asked = re.findall(r"^#print axioms (\S+)", text, re.M)
    t = time.time()
    proc = subprocess.Popen([LEAN, "-j1", "-DwarningAsError=true", path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = proc.stdout.read()
    _, status, use = os.wait4(proc.pid, 0)
    code = os.waitstatus_to_exitcode(status)
    proc.returncode = code
    found = dict(re.findall(r"'Cert\.(\S+)' depends on axioms: \[([^\]]*)\]", out))
    found.update({k: "" for k in re.findall(r"'Cert\.(\S+)' does not depend on any axioms", out)})
    ok = {k: {a.strip() for a in v.split(",") if a.strip()} <= AXIOMS for k, v in found.items()}
    good = code == 0 and bool(asked) and sorted(ok) == sorted(asked) and all(ok.values()) and not FORBIDDEN.search(text)
    return good, dict(exit=code, seconds=round(time.time() - t, 2), peak_rss_mib=use.ru_maxrss // 1024, axioms=found, output=out[:2000])


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    for o in ("primal-json", "dual-json", "dump-primal", "dump-dual", "result"): ap.add_argument("--" + o)
    ap.add_argument("--lean", default="auto", choices=["auto", "full", "infeasible", "unbounded", "endpoints"])
    ap.add_argument("--max-nnz", type=int, default=500000)
    ap.add_argument("--no-run", action="store_true")
    ap.add_argument("--bin", default=os.path.join(HERE, "..", "verify", "bin"))
    args = ap.parse_args(argv)
    try:
        need(bool(args.dump_primal) == bool(args.dump_dual), "give both dumps or none")
        text, info = certificate(args)
        with open(args.out, "w", encoding="utf-8") as f: f.write(text)
        info.update(lean_file=args.out, bytes=os.path.getsize(args.out), sha256=sha256(args.out))
        good = True
        if info["mode"] != "endpoints": good, info["binding"] = binding(args.out, info["model"]["file"], info["dialect"])
        if not args.no_run:
            accepted, info["lean"] = check(args.out)
            info["accepted"] = good = good and accepted
    except (Refused, OSError, KeyError, ValueError, subprocess.CalledProcessError) as e:
        print(f"REFUSED: {type(e).__name__}: {e}", file=sys.stderr)
        return 2
    if args.result: json.dump(info, open(args.result, "w"), indent=1)
    run = info.get("lean", {})
    print(f"{info['kind']} {info['mode']} entries {info.get('entries', 0)} {info['bytes']} bytes sha256 {info['sha256']}")
    if "binding" in info: print(f"binding to the MPS text: exit {info['binding']['exit']}, {info['binding']['seconds']} s, " + (info["binding"]["output"].strip().splitlines() or [""])[-1])
    if run: print(f"lean -j1: exit {run['exit']}, {run['seconds']} s, {run['peak_rss_mib']} MiB, axioms {sorted(set(', '.join(run['axioms'].values()).split(', ')))}, " + ("ACCEPTED" if good else "NOT ACCEPTED\n" + run["output"]))
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
