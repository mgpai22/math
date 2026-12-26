#!/usr/bin/env python3
"""Compares every number of a full Lean certificate with the MPS text of its model. Standard library only, no code of this project.

usage: verify_lean_binding.py MODEL.mps[.gz|.bz2|.zst] FILE.lean [--dialect KEY=VALUE]... [--json F]

  1. Reads the model file once: SHA-256 of its bytes, then the LP of its text (SPEC.md, with the dialect of the Lean header).
  2. Reads the Lean file byte by byte against the text that the emitter writes. Comments, statements, proofs, names, order and spaces
     must be equal. Only numbers are free, each in one spelling. The proof library must have a known SHA-256.
  3. Decodes the LP from the `Nat` chunks, and compares every entry, cost, row side, column bound and the offset exactly.
  4. Writes the canonical dump of the model in memory and compares its SHA-256, the one of the model file, and the size and the sense of
     the model with the header.

Exit 0: the Lean file is about this model. Exit 1: something differs. Exit 2: an input cannot be read. Lean itself must still
accept FILE.lean. This program does not check proofs. It prints the SHA-256 of the file, so that both can be shown to have the same one.
Two things in the comments are not checked: the name of the model file, and the 61-bit fingerprint. The author of the file chose the dialect
in its header, that is, how to read the MPS text. So the caller has to agree: a key without --dialect must have its default (SPEC.md, section 4),
else the file is not bound."""
import bz2, functools, gzip, hashlib, io, json, math, re, subprocess, sys, threading, zlib
from decimal import Context, Decimal
from fractions import Fraction as F

sys.set_int_max_str_digits(0)
LIBRARY = {  # SHA-256 of the text between `import Init` and `namespace Cert`
    "9b56982efe781663fc46267a57bc8928e2df714c9c02e59f3760d37822b223d0": "chunks",
    "cf916a8727e581096092714cbf8117b1fe3e510c9ec3f2b901eff45dcb96567a": "chunks, second layout",
    "7aa801d13a1b016ff8ec017519f127366d16cf5759dd4c313d1b7414ed40f730": "groups"}
KEYS = ("format", "negup", "dup", "sets", "nrows", "intdef", "inf")


class Differs(Exception): pass
class Unreadable(Exception): pass


def need(ok, why, kind=Differs):
    if not ok: raise kind(why)


# ------------------------------------------------------------------ the MPS text, by SPEC.md. Every text that the specification refuses is
# refused: the author of a Lean file chooses the dialect, and a reader that is less strict finds another LP in a public file. A number is (integer without trailing zeros, power of 10)

NUMBER = re.compile(r"([+-]?)([0-9]*)(?:\.([0-9]*))?(?:[eEdD]([+-]?[0-9]+))?\Z")
OBJ, DROP, BARE = -1, -2, ("FR", "MI", "PL", "BV")
SENSE = {"MAX": "max", "MAXIMIZE": "max", "MAXIMISE": "max", "MIN": "min", "MINIMIZE": "min", "MINIMISE": "min"}
def upper(t): return re.sub("[a-z]+", lambda m: m[0].upper(), t)


def number(t, seen={}):
    if t not in seen:
        m = NUMBER.match(t)
        need(m and (m[2] or m[3]), f"not a number: {t[:80]}", Unreadable); need(len((m[4] or "").lstrip("+-").lstrip("0")) <= 9 and abs(int(m[4] or 0) - len(m[3] or "")) <= 100000, f"the exponent of {t[:80]}", Unreadable)
        seen[t] = canonical(int(m[1] + (m[2] or "") + (m[3] or "")), int(m[4] or 0) - len(m[3] or ""))
    return seen[t]


def canonical(v, k):
    if not v: return 0, 0
    while v % 10 == 0: v //= 10; k += 1
    return v, k


def exact(q): return F(q[0]) * F(10) ** q[1]


def decimal(q):
    k = 0
    while q.denominator != 1: q *= 10; k -= 1; need(k > -200000, "not a decimal", Unreadable)
    return canonical(q.numerator, k)


def text_chunks(raw):
    """the text of a model file in pieces that end at a line end"""
    zstd = None
    if raw[:2] == b"\x1f\x8b": f = gzip.GzipFile(fileobj=io.BytesIO(raw))
    elif raw[:3] == b"BZh": f = bz2.BZ2File(io.BytesIO(raw))
    elif raw[:4] == b"\x28\xb5\x2f\xfd":
        zstd = subprocess.Popen(["zstd", "-dc"], stdin=subprocess.PIPE, stdout=subprocess.PIPE); f = zstd.stdout
        def feed():
            try: zstd.stdin.write(raw); zstd.stdin.close()
            except BrokenPipeError: pass    # its exit code tells why
        threading.Thread(target=feed, daemon=True).start()
    else: f = io.BytesIO(raw)
    rest = ""
    while b := f.read(1 << 24):
        t = rest + b.decode("latin-1"); k = t.rfind("\n") + 1; rest = t[k:]
        if k: yield t[:k - 1]
    if zstd and zstd.wait(): raise subprocess.CalledProcessError(zstd.returncode, "zstd")
    yield rest


def read_model(path, dia, keep=None):
    """the LP of the text. With `keep`, a set of rows: the entries of the other rows are read and counted, but not stored"""
    raw = open(path, "rb").read(); digest = hashlib.sha256(raw).hexdigest()
    bad = lambda why: Unreadable(f"line {n}: {why}")
    fixed, inf_at = dia["format"] == "fixed", None if dia["inf"] == "never" else F(dia["inf"])

    def value(t):
        """number or +-1 for an infinite one"""
        if re.fullmatch("[+-]?inf(?:inity)?", t, re.I | re.A):
            if inf_at is None: raise bad("infinite value")
            return -1 if t[0] == "-" else 1
        q = number(t)
        return (1 if q[0] > 0 else -1) if inf_at is not None and abs(q[0]) and len(str(abs(q[0]))) + q[1] > 0 and abs(exact(q)) >= inf_at else q

    def record(l):
        """one data line: type, column or set, [(name, number)], the word or the fixed field that starts an inline comment, kind of a marker"""
        if fixed:       # columns 2-3, 5-12, 15-22, 25-36, 40-47, 50-61. Every other column is blank
            if re.search("[\x00-\x1f]", l): raise bad("a control character")
            note = None
            for k in (14, 39):
                if sec != "ROWS" and l[k:k + 1] == "$": note = l[k:k + 8].rstrip(" "); l = l[:k]; break
            if (l[:1] + l[3:4] + l[12:14] + l[22:24] + l[36:39] + l[47:49] + l[61:]).strip(" "): raise bad("text outside the fixed columns")
            f = [l[1:3].strip(" "), l[4:12].rstrip(" "), l[14:22].rstrip(" "), l[24:36].strip(" "), l[39:47].rstrip(" "), l[49:61].strip(" ")]; two = bool(f[4] or f[5])
            if sec == "COLUMNS" and f[2] == "'MARKER'": return "", f[1], [], None, f[4]
            if (f[2] or f[3] or two) if sec == "ROWS" else two if sec == "BOUNDS" else f[0]: raise bad("a field that this section does not use")
            return f[0], f[1], [] if sec == "ROWS" else [(f[2], f[3])] + [(f[4], f[5])] * two, note, None
        if odd and re.search("[\x00-\x08\x0a-\x1f]", l): raise bad("a control character")
        w, note = split(l), None
        for k in range(2 if sec in ("ROWS", "BOUNDS") else 1, len(w)):
            if w[k][0] == "$" or w[k][0] == "*" and (k in (3, 5) if sec == "COLUMNS" else k >= (2 if w[0] in BARE else 3) if sec == "BOUNDS" else k >= 2): note = w[k]; w = w[:k]; break
        n = len(w)
        if sec == "ROWS": ok = n == 2
        elif sec == "BOUNDS": ok = 2 <= n <= 4 and (n > 2 or w[0] in BARE)
        else: ok = 2 <= n <= 5 and (sec != "COLUMNS" or n % 2 == 1)
        if not ok: raise bad(f"a record with {n} fields")
        if sec == "ROWS": return w[0], w[1], [], note, None
        if sec == "BOUNDS": c = 1 if n == 2 or n == 3 and w[0] not in BARE else 2; return w[0], w[1] if c == 2 else "", [(w[c], w[c + 1] if n > c + 1 else "")], note, None
        if sec == "COLUMNS" and n == 3 and w[1] == "'MARKER'": return "", w[0], [], note, w[2]
        return "", w[0] if n % 2 else "", list(zip(w[n % 2::2], w[n % 2 + 1::2])), note, None

    def lines():
        nonlocal split, odd
        for t in chunks:
            # fields are separated by blanks and tabs only. str.split() knows more separators. A control character is an error
            odd = bool(re.search(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x85\xa0]|\r(?!\n|\Z)", t)); split = str.split if not odd else lambda l: [w for w in re.split("[ \t]+", l) if w]
            yield from t.split("\n")

    def close():
        """the entries of the last column are complete"""
        nonlocal count
        if entry and last is not None: e = entry[-1]; count += sum(v[0] != 0 for v in e.values()); entry[-1] = {i: v for i, v in e.items() if v[0] and (keep is None or i in keep)} or none

    def in_set(name):
        """false for a record of another set than the first one of the section"""
        if sets.setdefault(sec, name) == name: return True
        if dia["sets"] == "reject": raise bad("a second set")
        return False

    chunks, split, odd, count, none = text_chunks(raw), str.split, False, 0, {}; del raw
    sec, wait, seen, sense, want, obj, n = None, None, set(), None, None, None, 0
    code, kind, col, entry, cost, rhs, rng, lo, hi, integer = {}, [], {}, [], {}, {}, {}, {}, {}, set()     # code: a row name -> its number, OBJ or DROP
    offset, inside, sets, last = None, False, {}, None
    for n, l in enumerate(lines(), 1):
        if l[-1:] == "\r": l = l[:-1]
        if not l.strip(" \t") or l[0] == "*": continue
        if sec == "COLUMNS" and l[0] in " \t":
            w = None if fixed or odd else split(l)
            if w and (len(w) == 3 and w[1][0] != "$" and w[1] != "'MARKER'" or len(w) == 5 and w[1][0] != "$" and w[3][0] not in "$*"): name, pairs = w[0], ((w[1], w[2]),) if len(w) == 3 else ((w[1], w[2]), (w[3], w[4]))      # the usual line
            else:
                _, name, pairs, note, marker = record(l)
                if marker is not None:
                    if marker not in ("'INTORG'", "'INTEND'") or inside == (marker == "'INTORG'"): raise bad("a marker that is unknown or out of order")
                    close(); last, inside = None, not inside; continue
                if note in code: raise bad("a row name that looks like a comment")
                if not name: raise bad("no column name")
            if name != last:
                if name in col: raise bad("a column in two blocks")
                close(); last = name; j = col[name] = len(entry); entry.append({})
                if inside: integer.add(j)
            for i, v in pairs:
                i, v = code[i], number(v)
                if i == DROP: continue
                at, key = (cost, j) if i == OBJ else (entry[j], i)
                if key in at:
                    if dia["dup"] == "reject": raise bad("an entry twice")
                    if dia["dup"] == "sum": at[key] = decimal(exact(at[key]) + exact(v))
                else: at[key] = v
            continue
        if l[0] not in " \t" or wait:       # a section, or the value of OBJSENSE or OBJNAME in any column
            if re.match(r"NAME(?:[ \t]|\Z)", l): w = ["NAME"]
            else:
                w = split(l); k = next((k for k in range(2, len(w)) if w[k][0] in "$*"), len(w))
                if odd and re.search("[\x00-\x08\x0a-\x1f]", l): raise bad("a control character")
                w = w[:k]
            s = upper(w[0])
            if wait:
                if len(w) != 1: raise bad(f"{wait} takes one word")
                if wait == "OBJSENSE": sense = SENSE.get(s); need(sense, f"line {n}: OBJSENSE {s}", Unreadable)
                else: want = w[0]
                wait = None; continue
            order = {"NAME": "ROWS" not in seen, "OBJSENSE": "COLUMNS" not in seen, "OBJNAME": "ROWS" not in seen, "ROWS": True, "COLUMNS": "ROWS" in seen, "RHS": "COLUMNS" in seen, "RANGES": "COLUMNS" in seen, "BOUNDS": "COLUMNS" in seen, "ENDATA": "COLUMNS" in seen}
            if s not in order: raise bad("section " + s)
            if len(w) > (2 if s in ("OBJSENSE", "OBJNAME") else 1): raise bad("extra words after " + s)
            if s in seen or not order[s]: raise bad(f"section {s} is repeated or out of order")
            seen.add(s)
            if s == "NAME": continue
            sec = s
            if s == "ENDATA": break
            if s in ("OBJSENSE", "OBJNAME"):
                if len(w) == 1: wait = s
                elif s == "OBJNAME": want = w[1]
                else: sense = SENSE.get(upper(w[1])); need(sense, f"line {n}: OBJSENSE {w[1]}", Unreadable)
            if s == "COLUMNS": need(want is None or obj == want, "OBJNAME is not an N row", Unreadable)
            continue
        if sec not in ("ROWS", "RHS", "RANGES", "BOUNDS"): raise bad("a data line outside the sections with data")
        t, name, pairs, note, _ = record(l)
        if sec == "ROWS":
            k = t if t in ("N", "L", "G", "E") else {"n": "N", "l": "L", "g": "G", "e": "E"}.get(t); need(k and name and name not in code, f"line {n}: the type or the name of a row", Unreadable)
            if k != "N": code[name] = len(kind); kind.append(k)
            elif obj is None and want in (None, name): obj = name; code[name] = OBJ
            else:
                if dia["nrows"] == "reject": raise bad("a second N row")
                code[name] = DROP
        elif sec == "BOUNDS":
            take = in_set(name); c, v = pairs[0]
            if t not in ("LO", "UP", "FX", "FR", "MI", "PL", "BV", "LI", "UI"): raise bad("bound type " + t)
            if note in code or note in col: raise bad("a declared name that looks like a comment")
            j = col[c]
            if t not in BARE: v = value(v)
            elif v: number(v)
            if v == 1 and t in ("LO", "LI", "FX") or v == -1 and t in ("UP", "UI", "FX"): raise bad("the wrong infinity")
            if not take: continue
            for at, types, b in ((lo, ("LO", "LI", "FX", "FR", "MI", "BV"), -1 if t in ("FR", "MI") else (0, 0) if t == "BV" else v), (hi, ("UP", "UI", "FX", "FR", "PL", "BV"), 1 if t in ("FR", "PL") else (1, 0) if t == "BV" else v)):
                if t in types:
                    if j in at: raise bad("a bound twice")
                    at[j] = b
            if t in ("LI", "UI", "BV"): integer.add(j)
        else:
            take = in_set(name)
            if note in code or note in col: raise bad("a declared name that looks like a comment")
            for i, v in pairs:
                i = code[i]
                if i in (OBJ, DROP):
                    v = number(v)       # an infinite value has no meaning here
                    if sec == "RANGES" and v[0]: raise bad("RANGES on an N row")
                    if sec == "RHS" and i == OBJ and take:
                        if offset is not None: raise bad("two RHS values for the objective")
                        offset = (-v[0], v[1])
                    continue
                v = value(v)
                if not take: continue
                at = rhs if sec == "RHS" else rng
                if i in at: raise bad("a side twice")
                at[i] = v
    else: raise Unreadable("no ENDATA")
    for _ in chunks: pass   # a damaged end of the container is an error too
    close(); offset = offset or (0, 0)
    sides = []
    for i, k in enumerate(kind):
        b, r = rhs.get(i, (0, 0)), rng.get(i)
        if not isinstance(b, tuple): need(r is None and (k, b) in (("L", 1), ("G", -1)), f"row {i}: the wrong infinity", Unreadable); sides.append((-1, 1)); continue
        l, u = -1 if k == "L" else b, 1 if k == "G" else b
        if r is not None:
            down = k == "L" or (k == "E" and (r if not isinstance(r, tuple) else r[0]) < 0)
            far = (-1 if down else 1) if not isinstance(r, tuple) else decimal(exact(b) - abs(exact(r)) if down else exact(b) + abs(exact(r)))
            l, u = (far, u) if down else (l, far)
        sides.append((l, u))
    box = []
    for j in range(len(entry)):
        l, u = lo.get(j, (0, 0)), hi.get(j, 1)
        if j not in lo and isinstance(u, tuple) and u[0] < 0:
            need(dia["negup"] != "reject", f"column {j}: negative upper bound", Unreadable)
            if dia["negup"] == "minf": l = -1
        if j not in lo and j not in hi and j in integer:
            need(dia["intdef"] != "reject", f"column {j}: integer without bounds", Unreadable)
            if dia["intdef"] == "one": u = (1, 0)
        need(l != 1 and u != -1, f"column {j}: the wrong infinity", Unreadable); box.append((l, u))
    sense = sense or "min"
    if sense == "max": cost, offset = {j: (-v[0], v[1]) for j, v in cost.items()}, (-offset[0], offset[1])
    return dict(sha256=digest, entry=entry, nonzeros=count, cost=cost, sides=sides, box=box, offset=offset, sense=sense, integers=len(integer))


def dump_digest(m, dialect, rows=None):
    """SHA-256 of the canonical dump (SPEC.md, section 5) of the model, or of some rows and the columns that they touch"""
    t = lambda q: q if isinstance(q, str) else ("-inf" if q < 0 else "inf") if isinstance(q, int) else str(q[0]) + (f"e{q[1]}" if q[1] else "")
    h, keep, touched, buf = hashlib.sha256(), None if rows is None else set(rows), [], [f"excert-model 1\ndialect {dialect}\n"]
    if keep is not None: buf.append(f"subset {len(keep)}\n")
    for j, e in enumerate(m["entry"]):
        e = sorted(e.items()) if keep is None else sorted((i, v) for i, v in e.items() if i in keep)
        if keep is not None and not e: continue
        touched.append(j); c = m["cost"].get(j)
        if c and c[0]: buf.append(f"c {j} {t(c)}\n")
        buf += [f"a {j} {i} {t(v)}\n" for i, v in e]
        if len(buf) > 100000: h.update("".join(buf).encode()); buf = []
    buf += [f"r {i} {t(l)} {t(u)}\n" for i, (l, u) in enumerate(m["sides"]) if keep is None or i in keep]
    buf += [f"b {j} {t(m['box'][j][0])} {t(m['box'][j][1])}\n" for j in touched]
    buf.append(f"o {t(m['offset'])}\ns {m['sense']}\ni {m['integers']}\nn {len(m['sides'])} {len(m['entry'])} {m['nonzeros']}\nend\n")
    h.update("".join(buf).encode()); return h.hexdigest()


# ------------------------------------------------------------------ the Lean file
#
# The whole file must be the text that the emitter writes, byte for byte, from the first `/-` to the last line. Only numbers are free, and
# each has one spelling: ASCII digits, no leading zero. Nothing is skipped and nothing is searched for, so there is no list of forbidden
# words: a byte that the layout does not have at its place is an error. Comments are part of the layout.

HOLE = {"n": rb"(0|[1-9][0-9]*)", "h": rb"0x(0|[1-9a-f][0-9a-f]*)", "r": rb"mkRat (0|[1-9][0-9]*|\(-[1-9][0-9]*\)) ([1-9][0-9]*)", "d": rb"([0-9a-f]{64})", "f": rb"([0-9a-f]{16})"}
VALUES = {"format": ("free", "fixed"), "negup": ("reject", "zero", "minf"), "dup": ("reject", "first", "sum"), "sets": ("reject", "first"), "nrows": ("drop", "reject"), "intdef": ("reject", "one", "inf"), "inf": ("1e20", "never")}
DECIDE = "by decide +kernel"


def rat(q): return f"mkRat ({q.numerator}) {q.denominator}" if q < 0 else f"mkRat {q.numerator} {q.denominator}"
def names(p, a, b): return "[" + ", ".join(f"{p}{k}" for k in range(a, b)) + "]"


@functools.lru_cache(None)
def pattern(t):
    """a fixed text with the holes {n} decimal, {h} hexadecimal, {r} rational, {d} SHA-256, {f} fingerprint"""
    parts = re.split(r"\{([nhrdf])\}", t); return re.compile(b"".join(HOLE[p] if k % 2 else re.escape(p.encode()) for k, p in enumerate(parts))), parts[1::2]


class Text:
    """the bytes of the file and the place up to which they are checked"""

    def __init__(self, b): self.b, self.at = b, 0
    def sees(self, t): return self.b.startswith(t.encode(), self.at)

    def fail(self, t):
        line = self.b.count(b"\n", 0, self.at) + 1; show = lambda s: repr(s[:90].decode("utf-8", "replace"))
        raise Differs(f"line {line} of the Lean file is not the text of a certificate. Expected {show(t.encode())}, found {show(self.b[self.at:self.at + 90])}")

    def lit(self, t):
        t = t.encode()
        if not self.b.startswith(t, self.at):
            k = next((k for k, (x, y) in enumerate(zip(t, self.b[self.at:self.at + len(t)])) if x != y), 0); self.at += k; self.fail(t[k:].decode("utf-8", "replace"))
        self.at += len(t)

    def get(self, t):
        """the numbers in the holes of the text t"""
        p, kinds = pattern(t); m = p.match(self.b, self.at)
        if not m: self.fail(t)
        self.at, g, out = m.end(), iter(m.groups()), []
        for k in kinds:
            v = next(g)
            if k == "r": n, d = int(v.strip(b"()")), int(next(g)); need(math.gcd(n, d) == 1, "a fraction that is not in lowest terms"); v = F(n, d)
            else: v = int(v) if k == "n" else int(v, 16) if k == "h" else v.decode()
            out.append(v)
        return out if len(out) != 1 else out[0]

    def items(self, one, between, end):
        """a list up to and with the text `end`"""
        out = []
        if not self.sees(end):
            out.append(self.get(one))
            while not self.sees(end): self.lit(between); out.append(self.get(one))
        self.lit(end); return out


def header(s):
    """the comment in front of the file, and the proof library"""
    s.lit("/- Exact LP certificate for "); m = re.compile(rb"((?:(?!/-|-/)[\x20-\x7e])+)\n").match(s.b, s.at); need(m, "the name in the header"); s.at = m.end(); h = dict(dump=None, part=False)
    new = s.sees("model_sha256 ")
    h["sha256"] = s.get("model_sha256 {d}\n" if new else "SHA-256 {d}\n")
    if new:
        if not s.sees("canonical_dump_sha256 "): raise Differs("no canonical_dump_sha256 in the header")
        h["dump"] = s.get("canonical_dump_sha256 {d}"); part = " (the rows of this file only)"; h["part"] = s.sees(part); s.lit(part * h["part"] + "\n")
    h["dims"] = s.get("{n} rows, {n} columns, {n} entries, objective sense "); h["sense"] = "max" if s.sees("max") else "min"; s.lit(h["sense"]); h["fingerprint"] = s.get(", fingerprint {f}\n")
    m = re.compile(rb"dialect ([a-z]+=[a-z0-9]+(?: [a-z]+=[a-z0-9]+)*)\n").match(s.b, s.at); need(m, "no dialect in the header"); s.at = m.end(); w = [q.split("=") for q in m[1].decode().split(" ")]
    h["dialect"] = dict(w); need(len(w) == 7 and set(h["dialect"]) == set(KEYS) and all(v in VALUES[k] for k, v in w), "the dialect in the header")
    s.lit("The LP is packed into numbers. `Excert.Model.toLP` says what they mean. The numbers come from the canonical dump on which both\nGMP verifiers agree byte by byte. "
          + ("excert/verify/verify_lean_binding.py reads the MPS text and this file and compares every number." if new else "The step from the MPS text to the numbers is outside the Lean proof.") + "\n   Written by excert_lean.py. -/\n")
    end = s.b.find(b"\nnamespace Cert\n", s.at); need(end >= 0, "not a full certificate"); h["layout"] = LIBRARY.get(hashlib.sha256(s.b[s.at:end]).hexdigest()); need(h["layout"], "the proof library in the file is not a known one")
    need(new == (h["layout"] == "groups"), "the header belongs to another layout"); s.at = end + 1; return h


def every(s, name, test, n, rows):
    """one theorem for each group and the theorem about all of them. `test` reads the proposition and returns its numbers"""
    kind, p = ("RowGroup", "R") if rows else ("ColGroup", "C"); T, L = "".join(w.capitalize() for w in name.split("_")), range(0, n, 64)
    s.lit(f"abbrev {T} (G : {kind}) : Prop := "); out = test(); s.lit(" = true\n")
    for k in range(n): s.lit(f"theorem {name}{k} : {T} {p}{k} := {DECIDE}\n")
    for k, a in enumerate(L): s.lit(f"theorem {name}L{k} : All {T} {p}L{k} := ⟨" + "".join(f"{name}{q}, " for q in range(a, min(a + 64, n))) + "trivial⟩\n")
    s.lit(f"theorem {name} : ∀ G ∈ {'row' if rows else 'col'}Groups, {T} G := All.flat (L := {names(p + 'L', 0, len(L))}) ⟨" + "".join(f"{name}L{k}, " for k in range(len(L))) + "trivial⟩\n")
    return out


def eps_text(s):
    en, ed = s.get("/-- The widening of the row sides. -/\ndef eps : Rat := (({n} : Nat) : Rat) / (({n} : Nat) : Rat)\n"); need(ed > 0 and math.gcd(en, ed) == 1, "eps is not in lowest terms"); return en, ed


def groups_text(s, mode, max_):
    """the layout with groups. Returns the numbers of the LP and the values in the theorems"""
    price, plan, rows, cols = mode != "unbounded", mode != "infeasible", None, None
    s.lit("open Excert\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n")
    if s.sees("/-- Row k"):
        s.lit("/-- Row k and column k of the LP are these rows and columns of the MPS file, counted from 0. -/\ndef rowIndex : List Nat := ["); rows = s.items("{n}", ", ", "]\n"); s.lit("def colIndex : List Nat := ["); cols = s.items("{n}", ", ", "]\n")

    def chunks(p):
        out = []
        while s.sees(f"noncomputable def {p}"): s.lit(f"noncomputable def {p}{len(out)} : Nat := nat_lit "); out.append(s.get("{h}\n"))
        return out
    s.lit("-- The matrix entries of a block of rows: (column, row in the block, coefficient) from the top, above a count of 16 bits.\n"); e = chunks("e"); y = []
    if price: s.lit("-- The prices of a block of rows.\n"); y = chunks("y")
    s.lit("-- Groups of rows. A block is ⟨row sides, entries⟩. A row side is (upper, lower) from the top.\n"); blocks, nr, c = [], 0, 0
    refs = re.compile(rb"\[((?:e[0-9]+(?:, e[0-9]+)*)?)\]")
    while s.sees("noncomputable def R") and not s.sees("noncomputable def RL"):
        s.lit(f"noncomputable def R{nr} : RowGroup := {{ rows := ["); first = len(blocks)
        while True:
            side = s.get("⟨nat_lit {h}, "); m = refs.match(s.b, s.at); need(m, f"the entries of R{nr}"); n = m[1].count(b",") + 1 if m[1] else 0; s.lit(names("e", c, c + n) + "⟩"); blocks.append((side, c, c + n)); c += n
            if s.sees("]"): break
            s.lit(", ")
        s.lit("]")
        if price: s.lit(", prices := " + names("y", first, len(blocks))); s.get(", side := nat_lit {n}, norm := nat_lit {n}, count := nat_lit {n}")
        s.lit(" }\n"); nr += 1
    need(c == len(e), "a chunk of entries is in no block"); need(not price or len(blocks) == len(y), "the number of the price chunks")
    s.lit("-- Groups of columns: (cost, upper bound, lower bound) from the top." + (" `order` holds the places of the entries in column order: chunk times 2^10 plus number in the chunk." if price else "") + "\n"); col, nc, seen = [], 0, 0
    while s.sees("noncomputable def C") and not s.sees("noncomputable def CL"):
        s.lit(f"noncomputable def C{nc} : ColGroup := {{ first := nat_lit {seen}, cols := ["); v = s.items("nat_lit {h}", ", ", "]"); col += v; seen += sum(low(16, q) for q in v)
        if plan: s.get(", plan := nat_lit {n}")
        if mode == "unbounded": s.get(", ray := nat_lit {n}")
        if price:
            s.lit(", order := ["); need(not s.sees("]"), "a group without columns")
            for k in range(len(v)): s.lit(", [" if k else "["); s.items("nat_lit {h}", ", ", "]")
            s.get("], bound := nat_lit {n}, count := nat_lit {n}")
        s.lit(" }\n"); nc += 1
    for p, kind, all_, n in (("R", "RowGroup", "rowGroups", nr), ("C", "ColGroup", "colGroups", nc)):
        for k, a in enumerate(range(0, n, 64)): s.lit(f"noncomputable def {p}L{k} : List {kind} := {names(p, a, min(a + 64, n))}\n")
        s.lit(f"noncomputable def {all_} : List {kind} := List.flatten {names(p + 'L', 0, (n + 63) // 64)}\n")
    M = s.get("noncomputable def M : Model where\n" + "".join(f"  {k} := nat_lit {{n}}\n" for k in ("wa", "wi", "wv", "ws", "wb", "wc", "da", "dc", "ds", "db")) + "  off := {r}\n  rows := rowGroups.flatMap RowGroup.rows\n  cols := colGroups.flatMap ColGroup.cols\n/-- The LP of this file. -/\nnoncomputable def lp : LP := M.toLP\n")

    def vector(n): s.lit(f"noncomputable def {n}T : List Nat := ["); s.items("nat_lit {h}", ",\n", "]\n"); s.lit(f"noncomputable def {n} : Vec := {{ "); s.get("w := nat_lit {n}, b := nat_lit {n}, den := nat_lit {n}, "); s.lit(f"tab := {n}T }}\n")
    if plan: vector("X")
    if mode == "unbounded": vector("Z")
    if price:
        s.lit("/-- Every chunk of entries with the prices of its rows. -/\nnoncomputable def table : List (Nat × Nat) := [" + ", ".join(f"(e{c}, y{k})" for k, (_, a, b) in enumerate(blocks) for c in range(a, b)) + "]\n")
        s.get("noncomputable def widths : Widths := { wy := nat_lit {n}, s := nat_lit {n}, wp := nat_lit {n}, W := nat_lit {n} }\n")
    out = {}
    if plan:
        en, ed = eps_text(s); out["eps"] = F(en, ed)

        def test(): w = s.get("allF (rowPlan M X {n} "); s.lit(f"(within M.ws (M.ds * {ed}) (M.da * X.den * {ed}) ({en} * M.ds * (M.da * X.den)))) G.rows"); return w
        W = every(s, "plan_row", test, nr, True); every(s, "plan_col", lambda: s.lit("colsPlan M X (within M.wb M.db X.den 0) G.cols G.first G.plan"), nc, False)
        P = out["P"] = s.get(f"theorem chain : chained colGroups 0 = true := {DECIDE}\n/-- The exact cost of the plan. -/\ndef P : Rat := {{r}}\n"); s.get(f"theorem cost_eq : M.off + num {{n}} / ((M.dc : Rat) * X.den) = P := {DECIDE}\n")
        s.lit(f"theorem plan_ok : lp.Feasible eps X.val ∧ lp.obj X.val = P :=\n  cost_eq ▸ Model.plan (W := {W}) (en := {en}) (ed := {ed}) ({DECIDE}) ({DECIDE}) ({DECIDE}) rfl rfl plan_row plan_col\n    chain ({DECIDE})\n")
    if price:
        every(s, "price_row", lambda: s.lit("G.dual M widths"), nr, True); k2 = every(s, "price_col", lambda: s.get("G.dual M widths table {n}"), nc, False)
        den, again, zr, zc, n = s.get(f"theorem table_ok : tableOk widths.s (chunkTable (rowGroups.flatMap RowGroup.pairs)) table = true := {DECIDE}\ntheorem priced : M.Priced widths {{n}} {{n}} rowGroups colGroups table {{n}} {{n}} {{n}} where\n"); need(again == k2, "two factors for the costs")
        s.lit("".join(f"  {k} := {v}\n" for k, v in (("pos", DECIDE), ("den", DECIDE), ("hr", "rfl"), ("hc", "rfl"), ("table", "table_ok"), ("rows", "price_row"), ("side", DECIDE), ("norm", DECIDE), ("cols", "price_col"), ("chain", DECIDE), ("bound", DECIDE), ("count", DECIDE))))
        if mode == "infeasible": infeasible_text(s, out, zr, zc, n)
        else: dual_text(s, out, max_, zr, zc, n, f"({den} : Nat)", f"(({den} : Nat) : Rat)")
    else:
        every(s, "ray_row", lambda: s.lit(f"allF (rowPlan M Z {W} (cone M.ws)) G.rows"), nr, True); every(s, "ray_col", lambda: s.lit("colsPlan M Z (cone M.wb) G.cols G.first G.ray"), nc, False)
        out["slope"] = s.get("/-- The cost of the ray. -/\ndef slope : Rat := {r}\n"); s.get(f"theorem slope_eq : num {{n}} / ((M.dc : Rat) * Z.den) = slope := {DECIDE}\n")
        s.lit(f"theorem ray_ok : lp.Recession Z.val ∧ ev lp.cost Z.val = slope :=\n  slope_eq ▸ Model.ray (W := {W}) ({DECIDE}) ({DECIDE}) rfl rfl ray_row ray_col chain ({DECIDE})\n"); unbounded_text(s, max_)
    wa, wi, wv, ws, wb, wc, da, dc, ds, db, off = M; E, S = [], []
    for side, a, b in blocks:
        f = fields(2 * ws, side)
        for q in range(a, b):
            for V in fields(wv, e[q]): i = low(wi, V >> wa); need(i < len(f), f"e{q}: an entry in no row"); E.append((len(S) + i, V >> wa + wi, num(low(wa, V))))
        S += f
    return numbers(E, S, [q for v in col for q in fields(wc, v)], ws, wb, off, (da, dc, ds, db), rows, cols), out


def chunks_text(s, mode, max_, second, fingerprint):
    """the two layouts before the groups. In the second one long lists are in parts and the vectors are noncomputable"""
    s.lit("open Excert\nset_option maxRecDepth 100000\n" + "set_option maxHeartbeats 0\nset_option compiler.extract_closed false\n" * second + "\n"); hide = "noncomputable " * second

    def table(n, pre=""):
        one = lambda n: (s.lit(f"{pre}def {n} : List Nat := ["), s.items("{h}", ",\n", "]\n"))[1]
        if not second or s.sees(f"{pre}def {n} : List Nat := ["): return one(n)
        out, k = [], 0
        while s.sees(f"{pre}def {n}P"): out += one(f"{n}P{k}"); k += 1
        need(k > 1, f"{n} is not at its place"); s.lit(f"{pre}def {n} : List Nat := " + " ++ (".join(f"{n}P{q}" for q in range(k)) + ")" * (k - 1) + "\n"); return out

    def vector(n, pre): table(n + "T", pre); s.lit(f"{pre}def {n} : Vec := {{ "); s.get("w := {n}, b := {n}, den := {n}, "); s.lit(f"tab := {n}T }}\n")
    e, side, col = table("entriesT"), table("sidesT"), table("colsT")
    wa, wi, wv, ws, wb, da, dc, ds, db, off, wc = s.get("def M : Model where\n" + "".join(f"  {k} := {{n}}\n" for k in ("wa", "wi", "wv", "ws", "wb", "da", "dc", "ds", "db")) + "  off := {r}\n  entries := entriesT\n  sides := sidesT\n  wc := {n}\n  cols := colsT\n/-- The LP of this file. -/\nnoncomputable def lp : LP := M.toLP\n")
    rows, cols, out = None, None, {}; S, C = [q for v in side for q in fields(2 * ws, v)], [q for v in col for q in fields(wc, v)]
    if s.sees("/-- Row k"): s.lit("/-- Row k and column k of the LP are these rows and columns of the MPS file, counted from 0. -/\n"); rows, cols = ([q for v in table(n) for q in fields(32, v)] for n in ("rowIndex", "colIndex"))
    if mode != "infeasible":
        vector("X", hide); en, ed = eps_text(s); out["eps"] = F(en, ed)
        s.lit(f"theorem plan_rows : rowsOk M X (within M.ws (Nat.mul M.ds {ed}) (Nat.mul (Nat.mul M.da X.den) {ed})\n    (Nat.mul (Nat.mul {en} M.ds) (Nat.mul M.da X.den))) (unpack (Nat.add M.ws M.ws) M.sides) 0\n    (unpack M.wv M.entries) = true := {DECIDE}\n")
        z, P = s.get(f"theorem plan_cols : colsOk M X (within M.wb M.db X.den 0) (unpack M.wc M.cols) 0 0 0 (isNum {{n}}) = true := by\n  decide +kernel\n/-- The exact cost of the plan. -/\ndef P : Rat := {{r}}\n"); out["P"] = P
        s.lit(f"theorem cost_eq : M.off + num {z} / ((M.dc : Rat) * X.den) = P := {DECIDE}\ntheorem plan_ok : lp.Feasible eps X.val ∧ lp.obj X.val = P :=\n  cost_eq ▸ Model.plan ({DECIDE}) ({DECIDE}) ({DECIDE}) plan_rows plan_cols\n")
    if mode != "unbounded":
        vector("Y", hide); s.lit("/-- The entries again, sorted by column. Each record holds the entry and its number. -/\n"); table("byColumn", hide); _, _, zr, zc, n = s.get("theorem priced : M.Priced Y {n} {n} byColumn {n} {n} {n} where\n")
        s.lit("".join(f"  {k} := {DECIDE}\n" for k in ("pos", "den", "count", "rows", "cols")))
        if mode == "infeasible": infeasible_text(s, out, zr, zc, n)
        else: dual_text(s, out, max_, zr, zc, n, "Y.den", "(Y.den : Rat)")
    else:
        vector("R", ""); z = s.get("theorem ray_rows : rowsOk M R (cone M.ws) (unpack (Nat.add M.ws M.ws) M.sides) 0 (unpack M.wv M.entries) = true := by\n  decide +kernel\ntheorem ray_cols : colsOk M R (cone M.wb) (unpack M.wc M.cols) 0 0 0 (isNum {n}) = true := " + DECIDE + "\n")
        out["slope"] = s.get("/-- The cost of the ray. -/\ndef slope : Rat := {r}\n"); s.lit(f"theorem slope_eq : num {z} / ((M.dc : Rat) * R.den) = slope := {DECIDE}\n")
        s.lit(f"theorem ray_ok : lp.Recession R.val ∧ ev lp.cost R.val = slope :=\n  slope_eq ▸ Model.ray ({DECIDE}) ({DECIDE}) ray_rows ray_cols\n"); unbounded_text(s, max_)
    f = s.get("-- Computed from the packed model. It must be {f}.\n"); need(mode == "infeasible" or f == fingerprint, "two fingerprints for one model")     # an infeasibility file has no costs
    s.lit("#eval M.fingerprint " + (f"(Array.range {len(S)}) (Array.range {len(C)})" if rows is None else "(unpack 32 rowIndex).toArray (unpack 32 colIndex).toArray") + "\n")
    return numbers([(low(wi, V >> wa), V >> wa + wi, num(low(wa, V))) for v in e for V in fields(wv, v)], S, C, ws, wb, off, (da, dc, ds, db), rows, cols), out


def infeasible_text(s, out, zr, zc, n):
    out["epsMin"] = s.get("/-- The least widening that the ray leaves open. -/\ndef epsMin : Rat := {r}\n"); need(out["epsMin"] > 0, "epsMin is not positive")
    s.lit(f"""theorem eps_eq : (num {zr} / M.ds + num {zc} / ((M.db : Rat) * M.da)) / (({n} : Nat) : Rat) = epsMin := {DECIDE}
/-- **No plan exists while every row side moves outward by less than epsMin.** The LP of this file holds a part of the rows of
the MPS file. More rows only remove plans. -/
theorem infeasible (e : Rat) (h : e < epsMin) (z : Nat → Rat) : ¬lp.Feasible e z :=
  priced.infeasible ({DECIDE}) (by rw [eps_eq]; exact h) z
/-- The LP itself has no plan. -/
theorem infeasible_exact (z : Nat → Rat) : ¬lp.Feasible 0 z := infeasible 0 ({DECIDE}) z
#print axioms infeasible
#print axioms infeasible_exact
""")


def unbounded_text(s, max_):
    s.lit(f"""/-- **The cost has no lower bound.** {'The MPS file maximizes, so its objective has no upper bound.' if max_ else ''} -/
theorem unbounded (B : Rat) : ∃ z, lp.Feasible eps z ∧ lp.obj z < B :=
  LP.unbounded plan_ok.1 ray_ok.1 (by rw [ray_ok.2]; decide +kernel) B
#print axioms unbounded
""")


def dual_text(s, out, max_, zr, zc, n, den, den_rat):
    """from the prices to the final theorems. N and k are the ones that P and D give"""
    P = out["P"]; s.get("/-- The dual value of the prices, and the sum of their absolute values. -/\ndef D0 : Rat := {r}\ndef norm1 : Rat := {r}\n")
    s.lit(f"""theorem dual_eq : M.off + num {zr} / ((M.ds : Rat) * {den}) + num {zc} / ((M.db : Rat) * {den} * M.da) = D0 := by
  decide +kernel
theorem norm_eq : (({n} : Nat) : Rat) / {den_rat} = norm1 := {DECIDE}
/-- A lower bound for every widening `e`. -/
theorem lower (e : Rat) (z : Nat → Rat) (h : lp.Feasible e z) : D0 - e * norm1 ≤ lp.obj z := by
  have := priced.lower ({DECIDE}) h
  rwa [dual_eq, norm_eq] at this
"""); D = out["D"] = s.get("def D : Rat := {r}\n")
    s.lit(f"""theorem bound_eq : D0 - eps * norm1 = D := {DECIDE}
/-- **D <= OPT(eps) <= P for the LP of this file.** No hypothesis is open. -/
theorem certified : (∃ z, lp.Feasible eps z ∧ lp.obj z = P) ∧ ∀ z, lp.Feasible eps z → D ≤ lp.obj z :=
  ⟨⟨X.val, plan_ok⟩, fun z h => bound_eq ▸ lower eps z h⟩
#print axioms certified
""")
    if max_: s.lit("""/-- The MPS file maximizes. Its objective is the negative of `lp.obj`. -/
theorem certified_max : (∃ z, lp.Feasible eps z ∧ -lp.obj z = -P) ∧ ∀ z, lp.Feasible eps z → -lp.obj z ≤ -D :=
  ⟨⟨X.val, plan_ok.1, by rw [plan_ok.2]⟩, fun z h => Rat.neg_le_neg (certified.2 z h)⟩
#print axioms certified_max
""")
    need(D <= P, "D is above P"); N = D if D > 0 else -P if P < 0 else F(1); k = out["k_ppm"] = F(math.ceil((P - D) / N * 10**15), 10**9)
    s.lit(f"""/-- The unit of the relative gap: D when D > 0, -P when P < 0, and 1 otherwise. -/
def N : Rat := {rat(N)}
/-- The relative gap in parts per million, rounded up at 9 decimals. -/
def k : Rat := {rat(k)}
theorem gap_ppm : (P - D) / N ≤ k / 10 ^ 6 :=
  (GeneralLP.rel_gap_iff ({DECIDE}) ({DECIDE})).mpr ({DECIDE})
#print axioms gap_ppm
""")
    if P == D: s.lit(f"""/-- The plan is optimal and P is the optimal value. -/
theorem optimal : ∀ z, lp.Feasible eps z → lp.obj X.val ≤ lp.obj z :=
  (GeneralLP.exact_optimal (Feasible := lp.Feasible eps) (cost := lp.obj) (D := D) (P := P) (scale := 1) ({DECIDE})
    plan_ok.1 (by rw [plan_ok.2]; exact Rat.le_refl) certified.2 ({DECIDE})).2.2
#print axioms optimal
""")
    elif D > 0: s.lit(f"""/-- Every plan costs at least D, and the plan of this file is within k ppm of every plan. -/
theorem interval : D ≤ lp.obj X.val ∧ lp.obj X.val ≤ P ∧ (P - D) / D ≤ k / 10 ^ 6 ∧
    ∀ z, lp.Feasible eps z → (lp.obj X.val - lp.obj z) / lp.obj z ≤ k / 10 ^ 6 :=
  GeneralLP.certified_interval (Feasible := lp.Feasible eps) (cost := lp.obj) ({DECIDE}) ({DECIDE})
    ({DECIDE}) plan_ok.1 (by rw [plan_ok.2]; exact Rat.le_refl) certified.2 ({DECIDE})
#print axioms interval
""")


def low(w, n): return n & ((1 << w) - 1)
def num(f): return -(f >> 1) if f & 1 else f >> 1
def opt(f): return num(f >> 1) if f & 1 else None


def fields(w, c):
    """the fields of a chunk. Bits above the last field mean nothing in Lean, and the emitter writes none"""
    k, c = low(16, c), c >> 16; mask = (1 << w) - 1; need(not c >> w * k, "bits behind the last field of a chunk"); return [(c >> w * t) & mask for t in range(k)]


def numbers(E, S, C, ws, wb, off, den, rows, cols):
    """entries [(row, column, numerator)], row sides, columns, offset, denominators, places in the MPS file. Everything as in `Excert.Model.toLP`"""
    for d in den: need(re.fullmatch(r"10*", str(d)), "a denominator is not a power of 10")
    return E, [(opt(low(ws, v)), opt(v >> ws)) for v in S], [(num(v >> 2 * wb), opt(low(wb, v)), opt(low(wb, v >> wb))) for v in C], off, den, [rows, cols]


def read_lean(b):
    """checks every byte b of the file. Returns the header, the name of the final theorem, the LP, the values in the theorems, and the SHA-256"""
    need(not b.startswith(b"/- ENDPOINTS ONLY"), "an endpoints certificate does not contain the model"); s = Text(b); h = header(s); s.lit("namespace Cert\n")
    final = next((k for k, t in (("infeasible", "\ntheorem infeasible (e : Rat)"), ("unbounded", "\ntheorem unbounded (B : Rat)")) if b.find(t.encode(), s.at) >= 0), "certified")     # a wrong guess only fails
    lp, out = groups_text(s, final, h["sense"] == "max") if h["layout"] == "groups" else chunks_text(s, final, h["sense"] == "max", "second" in h["layout"], h["fingerprint"])
    s.lit("\nend Cert\n")
    if s.at != len(b): s.fail("the end of the file")
    need(h["layout"] != "groups" or h["part"] == (final == "infeasible"), "the note about the rows in the header"); return h, final, lp, out, hashlib.sha256(b).hexdigest()


def compare(m, L, final):
    """every number of the file against the model. Returns the counts"""
    E, S, C, off, (da, dc, ds, db), index = L; rows, cols = index
    same = lambda den: (lambda v, q, seen={}: seen[den, v, q] if (den, v, q) in seen else seen.setdefault((den, v, q), F(v, den) == exact(q)))
    a, c_, s_, b_ = same(da), same(dc), same(ds), same(db)
    side = lambda f, v, q, inf: q == inf if v is None else isinstance(q, tuple) and f(v, q)
    need((rows is None) == (cols is None), "one index list only")
    whole = final != "infeasible"; need(not whole or rows is None, "a part of the rows proves only infeasibility")   # such a proof has the rows of its ray and no costs
    if rows is None: rows, cols = range(len(m["sides"])), range(len(m["box"]))
    need(len(S) == len(rows) and len(C) == len(cols), f"{len(S)} rows and {len(C)} columns in the file, {len(rows)} and {len(cols)} in the model")
    need(len(set(rows)) == len(rows) and len(set(cols)) == len(cols), "an index twice"); keep = set(rows)
    left = {(i, j): v for j in cols for i, v in m["entry"][j].items() if whole or i in keep}; count = len(left)
    need(whole or count == sum(i in keep for e in m["entry"] for i in e), "a column of these rows is missing")
    for i, j, v in E:
        q = left.pop((rows[i], cols[j]) if j < len(cols) else None, None)
        need(q is not None and a(v, q), f"entry of row {rows[i]}, column {cols[j] if j < len(cols) else j}: {F(v, da)} in the file, {q and exact(q)} in the model")
    need(not left, f"{len(left)} entries are missing, the first one at {next(iter(left), None)}")
    for k, (l, u) in enumerate(S): q = m["sides"][rows[k]]; need(side(s_, l, q[0], -1) and side(s_, u, q[1], 1), f"sides of row {rows[k]}: {l}/{ds}, {u}/{ds} in the file, {q} in the model")
    for k, (c, l, u) in enumerate(C):
        q = m["box"][cols[k]]; need(side(b_, l, q[0], -1) and side(b_, u, q[1], 1), f"bounds of column {cols[k]}: {l}/{db}, {u}/{db} in the file, {q} in the model")
        w = m["cost"].get(cols[k], (0, 0)); need(c_(c, w) if whole else c == 0, f"cost of column {cols[k]}: {F(c, dc)} in the file, {exact(w)} in the model")
    need(off == (exact(m["offset"]) if whole else 0), f"offset {off} in the file, {exact(m['offset'])} in the model")
    return count, None if whole else list(rows)


def main():
    a, out, choice = [], None, {k: v[0] for k, v in VALUES.items()}; todo = sys.argv[1:]
    while todo:
        t = todo.pop(0)
        if t in ("--json", "--dialect") and todo:
            q = todo.pop(0); k, _, v = q.partition("=")
            if t == "--json": out = q
            elif v in VALUES.get(k, ()): choice[k] = v
            else: print(f"unknown dialect setting {q}"); return 2
        else: a.append(t)
    if len(a) != 2 or any(t.startswith("--") for t in a): print(__doc__); return 2
    r = dict(model=a[0], lean_file=a[1], bound=False); code = 1
    try:
        h, final, lp, values, own = read_lean(open(a[1], "rb").read()); r.update(layout=h["layout"], theorem=final, lean_sha256=own); dia = h["dialect"]
        need(dia == choice, "the file reads the MPS text with " + ", ".join(f"{k}={dia[k]}" for k in KEYS if dia[k] != choice[k]) + ", and the caller did not choose this with --dialect")
        m = read_model(a[0], dia, None if final != "infeasible" or lp[5][0] is None else set(lp[5][0])); dialect = " ".join(f"{k}={dia[k]}" for k in KEYS)
        need(h["sha256"] == m["sha256"], f"model_sha256 is {h['sha256']} in the header, {m['sha256']} for the file")
        count, rows = compare(m, lp, final)
        digest = dump_digest(m, dialect, rows); need(h["dump"] in (None, digest), f"canonical_dump_sha256 is {h['dump']} in the header, {digest} for the model")
        size = [len(m["sides"]), len(m["box"]), m["nonzeros"]]; need(h["dims"] == size and h["sense"] == m["sense"], f"the header says {h['dims']} and {h['sense']}, the model has {size} and {m['sense']}")
        values = {k: str(v) for k, v in values.items()}; r.update(bound=True, model_sha256=m["sha256"], canonical_dump_sha256=digest, dump_digest_in_header=bool(h["dump"]), dialect=dialect, claims=values, entries=count, rows=len(rows or m["sides"]), columns=len(m["box"]), part_of_the_rows=rows is not None); code = 0
        print(f"BOUND: {count} entries, {r['rows']} rows, {r['columns']} columns of the model{' (only these rows are in the file)' if rows else ''}, all numbers equal. Theorem `{final}`. model_sha256 {m['sha256']} canonical_dump_sha256 {digest}{'' if h['dump'] else ' (not in this header)'} lean_sha256 {own}")
        print(f"The theorem says, for the LP of the MPS text in the dialect {dialect}: " + ", ".join(f"{k} = {v if len(v) < 60 else str(Context(prec=17).divide(Decimal(F(v).numerator), Decimal(F(v).denominator))) + ' rounded'}" for k, v in values.items()) + (". The MPS file maximizes, and these values are for the negative of its objective" if m["sense"] == "max" else ""))
    except Differs as e: r["reason"] = str(e); print(f"NOT BOUND: {e}")
    except (Unreadable, OSError, EOFError, zlib.error, UnicodeDecodeError, ValueError, KeyError, IndexError, TypeError, AttributeError, ZeroDivisionError, OverflowError, subprocess.CalledProcessError) as e: r["reason"] = f"{type(e).__name__}: {e}"; print(f"CANNOT READ: {r['reason']}"); code = 2
    if out: json.dump(r, open(out, "w"), indent=1)
    return code


if __name__ == "__main__": sys.exit(main())
