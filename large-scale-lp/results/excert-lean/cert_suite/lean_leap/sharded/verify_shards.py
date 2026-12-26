#!/usr/bin/env python3
"""Compares every number of a certificate in modules (excert_shard.py) with the MPS text of its model. Standard library only. It shares no code with the
emitter. The reader of the MPS text and the comparison are the ones of excert/verify/verify_lean_binding.py.

usage: verify_shards.py MODEL.mps[.gz|.bz2|.zst] DIR [--dialect KEY=VALUE]... [--json F]

  1. DIR must hold exactly the modules that `Cert` needs, and no other Lean file. The imports are fixed: libraries, data, `Model`, proofs, `Cert`.
  2. Every byte of every module must be the text of the emitter. Only numbers are free, each in one spelling. The two libraries must have the known
     SHA-256: ExcertCore holds the pinned library of the certificates in one file, ExcertShard only theorems and programs for the kernel.
  3. The LP is decoded from the numbers in `Cert.M` and compared with the MPS text: every entry, cost, row side, column bound and the offset.
  4. The canonical dump of the model is written again in memory. Its SHA-256, the one of the model file, and the size must be the ones in the header.

Exit 0: the certificate is about this model. Exit 1: something differs. Exit 2: an input cannot be read. This program does not check proofs. It prints
the SHA-256 of all modules together. check_shards.py lists the SHA-256 of the same files in check.json."""
import glob, hashlib, json, math, os, re, sys, zlib, subprocess
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "excert", "verify"))
import verify_lean_binding as V
from verify_lean_binding import need, Differs, Unreadable, names, rat, fields, low, num, DECIDE

SHARD = "137405c1bc605373ec3a8854ea5c236df087509c2879e00cf9a193f41ffd0dde"         # SHA-256 of ExcertShard.lean
HEAD = "\nnamespace Cert\nopen Excert\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n"
TAIL = "\nend Cert\n"
DATA, PROOFS = ("Plan", "Rows", "Cols"), ("PlanRows", "PlanCols", "PriceRows", "PriceCols")
D = f"({DECIDE})"


class Modules:
    """the files of a directory, by kind and number"""

    def __init__(self, path):
        self.path, self.files, self.digest = path, {}, {}
        for f in sorted(glob.glob(os.path.join(path, "*.lean"))): self.files[os.path.basename(f)[:-5]] = f
        self.kinds = {k: [n for n in self.files if re.fullmatch(k + "[0-9]{3,}", n)] for k in DATA + PROOFS}
        for k, v in self.kinds.items(): v.sort(key=lambda n: int(n[len(k):])); need(v == [f"{k}{i:03d}" for i in range(len(v))] and v, f"the modules {k}* are not numbered from 000")
        known = {"ExcertCore", "ExcertShard", "Model", "Cert"} | {n for v in self.kinds.values() for n in v}; need(set(self.files) == known, f"unknown or missing modules: {sorted(set(self.files) ^ known)[:5]}")

    def read(self, name):
        with open(self.files[name], "rb") as f: b = f.read()
        self.digest[name] = hashlib.sha256(b).hexdigest(); return b

    def body(self, name, imports, head=0):
        """the bytes of a module between its fixed first and last lines"""
        b = self.read(name); start = ("".join(f"import {i}\n" for i in imports) + HEAD).encode(); need(b.startswith(start, head) and b.endswith(TAIL.encode()), f"the first or the last lines of {name}"); return b[head + len(start):-len(TAIL)]

    def stream(self, kind, imports): return V.Text(b"".join(self.body(n, imports) for n in self.kinds[kind]))


def finish(s): need(s.at == len(s.b), "text behind the last definition") if s.at == len(s.b) else s.fail("the end of the modules")


SEG = re.compile(rb"Seg\.zero|\xe2\x9f\xa8nat_lit (?:0|[1-9][0-9]*), nat_lit (?:0|[1-9][0-9]*), nat_lit 0x(?:0|[1-9a-f][0-9a-f]*)\xe2\x9f\xa9")
def segment(s):
    m = SEG.match(s.b, s.at)
    if not m: s.fail("a segment")
    s.at = m.end()


def every(p, a, b): return "⟨" + "".join(f"{p}{g}, " for g in range(a, b)) + "trivial⟩"


def plan(s):
    k = 0
    while s.at < len(s.b):
        s.lit(f"noncomputable def XL{k} : List Seg := ["); segment(s)
        while not s.sees("]"): s.lit(",\n"); segment(s)
        s.lit("]\n"); k += 1
    return k


def rows(s):
    """the chunks of entries, the blocks (sides, first chunk, end), and the pieces of groups [(first group, end)] with the blocks of each group"""
    e, blocks, groups, pieces = [], [], [], []
    while s.at < len(s.b):
        first = len(groups)
        while not s.sees("noncomputable def RL"):
            g, start, table, sides = len(groups), len(blocks), [], []
            while not s.sees("noncomputable def R"):
                c, q = len(e), len(blocks)
                while s.sees("noncomputable def e"): s.lit(f"noncomputable def e{len(e)} : Nat := nat_lit "); e.append(s.get("{h}\n"))
                s.lit(f"noncomputable def s{q} : Seg := "); segment(s); s.lit("\n"); blocks.append((None, c, len(e))); table += [f"(e{t}, s{q})" for t in range(c, len(e))]
            s.lit(f"noncomputable def R{g} : RowGroup := {{ rows := [")
            for q in range(start, len(blocks)): _, a, b = blocks[q]; s.lit(", " if q > start else ""); blocks[q] = s.get("⟨nat_lit {h}, "), a, b; s.lit(names("e", a, b) + "⟩")
            need(len(blocks) > start, "a group without rows"); s.lit(f"] }}\nnoncomputable def T{g} : List (Nat × Seg) := [{', '.join(table)}]\n"); groups.append((start, len(blocks)))
        k = len(pieces); s.lit(f"noncomputable def RL{k} : List RowGroup := {names('R', first, len(groups))}\nnoncomputable def TL{k} : List (List (Nat × Seg)) := {names('T', first, len(groups))}\n"); need(len(groups) > first, "an empty piece"); pieces.append((first, len(groups)))
    return e, blocks, groups, pieces


def cols(s):
    """the chunks of columns, and the pieces with the first column of each group"""
    col, first, pieces, seen = [], [], [], 0
    while s.at < len(s.b):
        start = len(first)
        while not s.sees("noncomputable def CL"): s.lit(f"noncomputable def C{len(first)} : ColGroup := {{ first := nat_lit {seen}, cols := ["); v = s.items("nat_lit {h}", ", ", "]"); s.lit(" }\n"); col += v; first.append(seen); seen += sum(low(16, q) for q in v)
        k = len(pieces); s.lit(f"noncomputable def CL{k} : List ColGroup := {names('C', start, len(first))}\n"); need(len(first) > start, "an empty piece"); pieces.append((start, len(first)))
    return col, first + [seen], pieces


def sizes(s, n):
    """a list of tuples with n numbers"""
    one = "⟨" + ", ".join(["nat_lit {n}"] * n) + "⟩"; s.lit("["); s.items(one, ", ", "]")


def proofs(m, groups, rp, first, cp, en, ed, r, chunk):
    """the modules with the theorems of the groups and of the pieces"""
    s = m.stream("PlanRows", ["Model"])
    for k, (a, b) in enumerate(rp):
        for g in range(a, b): s.lit(f"theorem pr{g} : RowsOK M X.val eps R{g}.rows :=\n  rowsTest_spec (en := nat_lit {en}) (ed := nat_lit {ed}) (S := "); sizes(s, 3); s.lit(f") {D}\n")
        s.lit(f"theorem prL{k} : RowsOK M X.val eps (RL{k}.flatMap RowGroup.rows) :=\n  RowsOK.all (L := [{', '.join(f'R{g}.rows' for g in range(a, b))}]) {every('pr', a, b)} rfl\n")
    finish(s); s = m.stream("PlanCols", ["Model"])
    for k, (a, b) in enumerate(cp):
        for g in range(a, b):
            s.lit(f"noncomputable def cp{g} : CostClaim := ⟨C{g}.cols, nat_lit {first[g]}, nat_lit {first[g + 1]}, "); s.get("num (nat_lit {n}) / ((nat_lit {n} : Nat) : Rat)⟩\n")
            s.lit(f"theorem pc{g} : cp{g}.Holds M X.val := colsTest_spec "); s.get("(W := nat_lit {n}) (G := nat_lit {n}) "); s.lit(D + "\n")
        s.lit(f"noncomputable def cpL{k} : CostClaim := ⟨CL{k}.flatMap ColGroup.cols, nat_lit {first[a]}, nat_lit {first[b]}, "); s.get("{r}⟩\n")
        s.lit(f"theorem pcL{k} : cpL{k}.Holds M X.val :=\n  CostClaim.all (L := {names('cp', a, b)}) {every('pc', a, b)} {D} rfl {D}\n")
    finish(s); s = m.stream("PriceRows", ["Model"])
    for k, (a, b) in enumerate(rp):
        for g in range(a, b):
            s.lit(f"noncomputable def rq{g} : RowClaim := ⟨R{g}.rows, [T{g}], "); s.get("num (nat_lit {n}) / ((M.ds : Rat) * (nat_lit {n} : Nat)), (nat_lit {n} : Nat) / ((nat_lit {n} : Nat) : Rat), nat_lit {n}⟩\n")
            s.lit(f"theorem qr{g} : rq{g}.Holds M (nat_lit {chunk}) (nat_lit {r}) := rowPrices_spec (Y := {names('s', *groups[g])}) {D}\n")
        s.lit(f"noncomputable def rqL{k} : RowClaim := ⟨RL{k}.flatMap RowGroup.rows, TL{k}, "); s.get("{r}, {r}, nat_lit {n}⟩\n")
        s.lit(f"theorem qrL{k} : rqL{k}.Holds M (nat_lit {chunk}) (nat_lit {r}) :=\n  RowClaim.all (L := {names('rq', a, b)}) {every('qr', a, b)} rfl rfl {D} {D} {D}\n")
    finish(s); s = m.stream("PriceCols", ["Model"])
    for k, (a, b) in enumerate(cp):
        for g in range(a, b):
            s.lit(f"noncomputable def O{g} : List (List Nat) := ["); need(not s.sees("]"), "a group without columns")
            while True:
                s.lit("["); s.items("nat_lit {h}", ", ", "]")
                if s.sees("]"): break
                s.lit(", ")
            s.lit(f"]\nnoncomputable def cq{g} : ColClaim := ⟨C{g}.cols, nat_lit {first[g]}, nat_lit {first[g + 1]}, "); s.get("{r} / (M.db : Rat), nat_lit {n}⟩\n")
            s.lit(f"theorem qc{g} : cq{g}.Holds M K := colPrices_spec (O := O{g}) (S := "); sizes(s, 5); s.lit(f") {D}\n")
        s.lit(f"noncomputable def cqL{k} : ColClaim := ⟨CL{k}.flatMap ColGroup.cols, nat_lit {first[a]}, nat_lit {first[b]}, "); s.get("{r}, nat_lit {n}⟩\n")
        s.lit(f"theorem qcL{k} : cqL{k}.Holds M K :=\n  ColClaim.all (L := {names('cq', a, b)}) {every('qc', a, b)} {D} rfl {D} {D}\n")
    finish(s)


def final(s, nr, nc, end, max_):
    """the root module. Returns eps-free claims: P and D"""
    r, c = names("RL", 0, nr), names("CL", 0, nc); P = s.get("def P : Rat := {r}\n")
    s.lit(f"theorem plan_rows : RowsOK M X.val eps M.rows :=\n  RowsOK.all (L := {r}.map fun G => G.flatMap RowGroup.rows) {every('prL', 0, nr)} (flatMap_pieces RowGroup.rows {r})\n"
          f"theorem plan_cols : ColsOK M X.val (nat_lit 0) (nat_lit {end}) M.cols ("); cost = s.get("{r}")
    s.lit(f") :=\n  CostClaim.all (L := {names('cpL', 0, nc)}) {every('pcL', 0, nc)} {D} (flatMap_pieces ColGroup.cols {c}) {D}\n"
          f"theorem cost_eq : M.off + ({rat(cost)}) / (M.dc : Rat) = P := {DECIDE}\ntheorem plan_ok : lp.Feasible eps X.val ∧ lp.obj X.val = P := cost_eq ▸ plan_of plan_rows plan_cols\n"
          "theorem price_rows : RowPiece M K.s K.r M.rows K.tab.flatten ("); v = s.get("{r}"); s.lit(") ("); n = s.get("{r}"); s.lit(") (nat_lit "); count = s.get("{n}")
    s.lit(f") :=\n  RowClaim.all (L := {names('rqL', 0, nr)}) {every('qrL', 0, nr)} (flatMap_pieces RowGroup.rows {r}) rfl {D} {D} {D}\ntheorem price_cols : ColPiece M K (nat_lit 0) (nat_lit {end}) M.cols ("); z = s.get("{r}")
    s.lit(f") (nat_lit {count}) :=\n  ColClaim.all (L := {names('cqL', 0, nc)}) {every('qcL', 0, nc)} {D} (flatMap_pieces ColGroup.cols {c}) {D} {D}\n/-- The dual value of the prices, and the sum of their absolute values. -/\n"); s.get("def D0 : Rat := {r}\n"); s.lit(f"def norm1 : Rat := {rat(n)}\n")
    s.lit(f"""theorem dual_eq : M.off + ({rat(v)}) + ({rat(z)}) / (M.da : Rat) = D0 := {DECIDE}
/-- A lower bound for every widening `e`. -/
theorem lower (e : Rat) (z : Nat → Rat) (h : lp.Feasible e z) : D0 - e * norm1 ≤ lp.obj z :=
  dual_eq ▸ lower_of {D} {D} price_rows price_cols {D} h
"""); d = s.get("def D : Rat := {r}\n")
    s.lit(f"""theorem bound_eq : D0 - eps * norm1 = D := {DECIDE}
/-- **D <= OPT(eps) <= P for the LP of these modules.** No hypothesis is open. -/
theorem certified : (∃ z, lp.Feasible eps z ∧ lp.obj z = P) ∧ ∀ z, lp.Feasible eps z → D ≤ lp.obj z :=
  ⟨⟨X.val, plan_ok⟩, fun z h => bound_eq ▸ lower eps z h⟩
#print axioms certified
""")
    if max_: s.lit("""/-- The MPS file maximizes. Its objective is the negative of `lp.obj`. -/
theorem certified_max : (∃ z, lp.Feasible eps z ∧ -lp.obj z = -P) ∧ ∀ z, lp.Feasible eps z → -lp.obj z ≤ -D :=
  ⟨⟨X.val, plan_ok.1, by rw [plan_ok.2]⟩, fun z h => Rat.neg_le_neg (certified.2 z h)⟩
#print axioms certified_max
""")
    need(d <= P, "D is above P"); N = d if d > 0 else -P if P < 0 else F(1); k = F(math.ceil((P - d) / N * 10**15), 10**9)
    s.lit(f"""/-- The unit of the relative gap: D when D > 0, -P when P < 0, and 1 otherwise. -/
def N : Rat := {rat(N)}
/-- The relative gap in parts per million, rounded up at 9 decimals. -/
def k : Rat := {rat(k)}
theorem gap_ppm : (P - D) / N ≤ k / 10 ^ 6 :=
  (GeneralLP.rel_gap_iff {D} {D}).mpr {D}
#print axioms gap_ppm
""")
    if P == d: s.lit(f"""/-- The plan is optimal and P is the optimal value. -/
theorem optimal : ∀ z, lp.Feasible eps z → lp.obj X.val ≤ lp.obj z :=
  (GeneralLP.exact_optimal (Feasible := lp.Feasible eps) (cost := lp.obj) (D := D) (P := P) (scale := 1) {D}
    plan_ok.1 (by rw [plan_ok.2]; exact Rat.le_refl) certified.2 {D}).2.2
#print axioms optimal
""")
    elif d > 0: s.lit(f"""/-- Every plan costs at least D, and the plan of this file is within k ppm of every plan. -/
theorem interval : D ≤ lp.obj X.val ∧ lp.obj X.val ≤ P ∧ (P - D) / D ≤ k / 10 ^ 6 ∧
    ∀ z, lp.Feasible eps z → (lp.obj X.val - lp.obj z) / lp.obj z ≤ k / 10 ^ 6 :=
  GeneralLP.certified_interval (Feasible := lp.Feasible eps) (cost := lp.obj) {D} {D}
    {D} plan_ok.1 (by rw [plan_ok.2]; exact Rat.le_refl) certified.2 {D}
#print axioms interval
""")
    finish(s); return P, d, k


def header(b):
    """the comment of the root module"""
    s = V.Text(b); s.lit("/- Exact LP certificate for "); m = re.compile(rb"((?:(?!/-|-/)[\x20-\x7e])+)\n").match(b, s.at); need(m, "the name in the header"); s.at = m.end()
    h = dict(sha256=s.get("model_sha256 {d}\n"), dump=s.get("canonical_dump_sha256 {d}\n"), dims=s.get("{n} rows, {n} columns, {n} entries, objective sense ")); h["sense"] = "max" if s.sees("max") else "min"; s.lit(h["sense"]); h["fingerprint"] = s.get(", fingerprint {f}\n")
    m = re.compile(rb"dialect ([a-z]+=[a-z0-9]+(?: [a-z]+=[a-z0-9]+)*)\n").match(b, s.at); need(m, "no dialect in the header"); s.at = m.end(); w = [q.split("=") for q in m[1].decode().split(" ")]; h["dialect"] = dict(w)
    need(len(w) == 7 and set(h["dialect"]) == set(V.KEYS) and all(v in V.VALUES[k] for k, v in w), "the dialect in the header")
    s.lit("The LP is packed into numbers in the modules Rows* and Cols*. `Excert.Model.toLP` says what they mean. verify_shards.py reads the MPS text and\nall modules and compares every number.\n   Written by excert_shard.py. -/\n"); return h, s.at


def read(path):
    """checks every byte of all modules. Returns the header, the LP, the claims, and one SHA-256 for all modules"""
    m = Modules(path); core, shard = m.read("ExcertCore"), m.read("ExcertShard"); start = b"import Init"; need(core.startswith(start) and core.endswith(b"\n\n"), "the library ExcertCore")
    need(V.LIBRARY.get(hashlib.sha256(core[:-1]).hexdigest()) == "groups", "ExcertCore is not the known library"); need(hashlib.sha256(shard).hexdigest() == SHARD, "ExcertShard is not the known library")
    lib = ["ExcertShard"]; s = m.stream("Plan", lib); nx = plan(s); finish(s); s = m.stream("Rows", lib); e, blocks, groups, rp = rows(s); finish(s); s = m.stream("Cols", lib); col, first, cp = cols(s); finish(s); del s
    s = V.Text(m.body("Model", [n for k in DATA for n in m.kinds[k]])); s.lit(f"noncomputable def rowGroups : List RowGroup := List.flatten {names('RL', 0, len(rp))}\nnoncomputable def colGroups : List ColGroup := List.flatten {names('CL', 0, len(cp))}\n\n")
    M = s.get("noncomputable def M : Model where\n" + "".join(f"  {k} := nat_lit {{n}}\n" for k in ("wa", "wi", "wv", "ws", "wb", "wc", "da", "dc", "ds", "db")) + "  off := {r}\n  rows := rowGroups.flatMap RowGroup.rows\n  cols := colGroups.flatMap ColGroup.cols\n/-- The LP of these modules. -/\nnoncomputable def lp : LP := M.toLP\n/-- The plan. -/\n")
    s.get("noncomputable def X : Plan := { b := nat_lit {n}, h := nat_lit {n}, tab := "); s.lit(names("XL", 0, nx) + " }\n/-- Every chunk of entries with the prices of its rows. -/\n"); _, r, chunk, _ = s.get("noncomputable def K : Table := { u := nat_lit {n}, r := nat_lit {n}, s := nat_lit {n}, wp := nat_lit {n}, tab := ")
    s.lit(names("TL", 0, len(rp)) + " }\n"); en, ed = V.eps_text(s); finish(s); proofs(m, groups, rp, first, cp, en, ed, r, chunk)
    root = m.read("Cert"); h, at = header(root); s = V.Text(m.body("Cert", [n for k in PROOFS for n in m.kinds[k]], at)); P, d, k = final(s, len(rp), len(cp), first[-1], h["sense"] == "max")
    wa, wi, wv, ws, wb, wc, da, dc, ds, db, off = M; E, S = [], []
    for side, a, b in blocks:
        f = fields(2 * ws, side)
        for q in range(a, b):
            for v in fields(wv, e[q]): i = low(wi, v >> wa); need(i < len(f), f"e{q}: an entry in no row"); E.append((len(S) + i, v >> wa + wi, num(low(wa, v))))
            e[q] = None
        S += f
    lp = V.numbers(E, S, [q for v in col for q in fields(wc, v)], ws, wb, off, (da, dc, ds, db), None, None)
    own = hashlib.sha256("".join(f"{m.digest[n]}  {n}.lean\n" for n in sorted(m.digest)).encode()).hexdigest(); need(set(m.digest) == set(m.files), "a module was not read"); return h, lp, dict(eps=F(en, ed), P=P, D=d, k_ppm=k), own, len(m.files)


def main():
    a, out, choice = [], None, {k: v[0] for k, v in V.VALUES.items()}; todo = sys.argv[1:]
    while todo:
        t = todo.pop(0)
        if t in ("--json", "--dialect") and todo:
            q = todo.pop(0); k, _, v = q.partition("=")
            if t == "--json": out = q
            elif v in V.VALUES.get(k, ()): choice[k] = v
            else: print(f"unknown dialect setting {q}"); return 2
        else: a.append(t)
    if len(a) != 2 or any(t.startswith("--") for t in a): print(__doc__); return 2
    r = dict(model=a[0], directory=a[1], bound=False); code = 1
    try:
        h, lp, values, own, files = read(a[1]); r.update(theorem="certified", modules=files, modules_sha256=own); dia = h["dialect"]
        need(dia == choice, "the modules read the MPS text with " + ", ".join(f"{k}={dia[k]}" for k in V.KEYS if dia[k] != choice[k]) + ", and the caller did not choose this with --dialect")
        m = V.read_model(a[0], dia); dialect = " ".join(f"{k}={dia[k]}" for k in V.KEYS); need(h["sha256"] == m["sha256"], f"model_sha256 is {h['sha256']} in the header, {m['sha256']} for the file")
        count, _ = V.compare(m, lp, "certified"); digest = V.dump_digest(m, dialect); need(h["dump"] == digest, f"canonical_dump_sha256 is {h['dump']} in the header, {digest} for the model")
        size = [len(m["sides"]), len(m["box"]), m["nonzeros"]]; need(h["dims"] == size and h["sense"] == m["sense"], f"the header says {h['dims']} and {h['sense']}, the model has {size} and {m['sense']}")
        r.update(bound=True, model_sha256=m["sha256"], canonical_dump_sha256=digest, dialect=dialect, claims={k: str(v) for k, v in values.items()}, entries=count, rows=size[0], columns=size[1]); code = 0
        print(f"BOUND: {count} entries, {size[0]} rows, {size[1]} columns of the model in {files} modules, all numbers equal. Theorem `certified`. model_sha256 {m['sha256']} canonical_dump_sha256 {digest} modules_sha256 {own}")
    except Differs as e: r["reason"] = str(e); print(f"NOT BOUND: {e}")
    except (Unreadable, OSError, EOFError, zlib.error, UnicodeDecodeError, ValueError, KeyError, IndexError, TypeError, AttributeError, ZeroDivisionError, OverflowError, subprocess.CalledProcessError) as e: r["reason"] = f"{type(e).__name__}: {e}"; print(f"CANNOT READ: {r['reason']}"); code = 2
    if out: json.dump(r, open(out, "w"), indent=1)
    return code


if __name__ == "__main__": sys.exit(main())
