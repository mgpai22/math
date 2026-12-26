#!/usr/bin/env python3
"""What does a full certificate prove, seen from the kernel export and not from the text of the Lean file?

usage: statement_check.py EXPORT.ndjson [--lean] FILE.lean [--library-hash H] [--inductive-hash H] [--json F]
       EXPORT comes from `leanexport`, the input of nanoda and con-leche

  1. The type of the final theorem is, term by term, the known statement (optimal value interval, infeasible, or unbounded): `Excert.LP.Feasible`
     and `Excert.LP.obj` applied to `Cert.lp`. A file that defines its own `Cert.lp.Feasible` fails here.
  2. The value of `Cert.lp` is `Excert.Model.toLP Cert.M`. `Cert.M` is `Excert.Model.mk` of the ten numbers of the text, the offset, and exactly
     `rowGroups.flatMap RowGroup.rows` and `colGroups.flatMap ColGroup.cols`. The layouts before the groups are refused.
  3. Every definition that the statement needs, outside `Cert`, has one structural SHA-256 (`library hash`). It must be the pinned one, so nobody
     can give `Excert.LP.obj` another meaning. A second pinned digest holds the constructors of the inductive types, a third one the axioms.
  4. Every definition of `Cert` that the statement needs is a chunk, a group or a list of them, and the kernel holds the same tree as the
     text: numbers, names, fields and order. A definition with another name, or with any other term inside, fails.
  5. eps, P, D (or epsMin) are numerals with the standard instances only, and equal to the text. They are printed as exact fractions.

Exit 0: all of this holds. Exit 1: something does not. Exit 2: usage, or a file that cannot be opened.

THIS PROGRAM NEVER OPENS THE MPS FILE. It says that the theorem is about the numbers of FILE.lean, not that these numbers are the ones of a
model. Only together with `verify_lean_binding.py MODEL FILE.lean` on the same file, that is, with the same lean_sha256 in both reports, does
the theorem speak about the MPS file. The kernels must accept the export with the same export_sha256. This program checks no proof."""
import argparse, hashlib, json, re, sys
from fractions import Fraction as F

sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000)
FEAS, OBJ = "(Excert.LP.Feasible Cert.lp Cert.eps #{0})", "(Excert.LP.obj Cert.lp #{0})"
WANT = {  # final theorem: its statement, the numbers in it, the pinned library hash
    "Cert.certified": ("(And (Exists (Nat to Rat) (fun #0 : (Nat to Rat), (And " + FEAS.format(0) + " (Eq Rat " + OBJ.format(0) + " Cert.P)))) (forall #0 : (Nat to Rat), (forall #1 : " + FEAS.format(0)
                       + ", (LE.le Rat Rat.instLE Cert.D " + OBJ.format(0) + "))))", ("eps", "P", "D"), "2598b541599d8b892dce028d9af0318ac4ac190921a3d8c5505cf58c6384919d"),
    "Cert.infeasible": ("(forall #0 : Rat, (forall #1 : (LT.lt Rat Rat.instLT #0 Cert.epsMin), (forall #2 : (Nat to Rat), (Not (Excert.LP.Feasible Cert.lp #0 #2)))))", ("epsMin",),
                        "305b6b54e590da2ad6b73ff4c6ee6b0bbab520bb4abf38d695d5ca56ad093749"),
    "Cert.unbounded": ("(forall #0 : Rat, (Exists (Nat to Rat) (fun #1 : (Nat to Rat), (And " + FEAS.format(1) + " (LT.lt Rat Rat.instLT " + OBJ.format(1) + " #0)))))", ("eps",), "d78da33366d16b80642a6b932f7a7e11536383e676f554fa9b9720100b5c3f50")}
INDUCTIVE = "5bf0a385d78eac909910ee3365a3ffa9b790fa34303ffbcc6c7cb84170417ce6"      # names and types of the constructors and recursors behind the statements
AXIOMS = {"propext": "85c4c16e20dc81d33fc9826a13017bd98c7410956c0977c14112d14e06e95b10", "Classical.choice": "27c30d56def416a01b09301205eed9148951fe5b9882e0760e8ea668b2adaeaa", "Quot.sound": "4a8471ef3272dac4c88f899bb4029274731c230f5d002fcfd4fb01b1d31dba16"}  # name: digest of the type
FLAT = ("(List.flatMap Excert.RowGroup Excert.RowBlock Excert.RowGroup.rows Cert.rowGroups)", "(List.flatMap Excert.ColGroup Nat Excert.ColGroup.cols Cert.colGroups)")
WIDTHS = ("wa", "wi", "wv", "ws", "wb", "wc", "da", "dc", "ds", "db")
FIELDS = {"RowBlock": ("sides", "entries"), "RowGroup": ("rows", "prices", "side", "norm", "count"), "ColGroup": ("first", "cols", "order", "plan", "ray", "bound", "count")}  # in the order of the constructors
LISTS = ("rows", "prices", "cols", "order")                         # fields with the default []. The default of the others is 0
DATA = re.compile(r"(?:[eyRC]|RL|CL)(?:0|[1-9][0-9]*)|rowGroups|colGroups")
PLAIN = re.compile(r"(?![0-9]+\Z)[^\s().:,#«»]+")


class Wrong(Exception): pass


def fail(why): raise Wrong(why)
def digest(*p): return hashlib.sha256(b"\0".join(p)).digest()
def raw(s): return str(s).encode()


# ------------------------------------------------------------------ the export

N, E, H, L, C, BLOCK, AXIOM = [""], [], [], [b"z"], {}, {}, []       # names, terms, digests of terms, digests of levels, constants, inductive blocks, axioms


def declare(name, *v):
    if name in C: fail(f"{name} is declared twice")
    C[name] = v


def expression(o):
    """the term of one line, and its digest without the names of bound variables"""
    if "app" in o: e = "app", o["app"]["fn"], o["app"]["arg"]; return e, digest(b"a", H[e[1]], H[e[2]])
    if "const" in o: e = "const", N[o["const"]["name"]]; return e, digest(b"c", raw(e[1]), *[L[u] for u in o["const"]["us"]])
    if "bvar" in o: e = "bvar", o["bvar"]; return e, digest(b"b", raw(e[1]))
    for k in ("lam", "forallE"):
        if k in o: e = k, o[k]["type"], o[k]["body"]; return e, digest(raw(k), H[e[1]], H[e[2]])
    if "letE" in o: q = o["letE"]; e = "letE", q["type"], q["value"], q["body"]; return e, digest(b"l", *[H[x] for x in e[1:]])
    if "natVal" in o: e = "nat", int(o["natVal"]); return e, digest(b"n", raw(e[1]))
    if "strVal" in o: e = "str", o["strVal"]; return e, digest(b"s", raw(e[1]))
    if "proj" in o: q = o["proj"]; e = "proj", N[q["typeName"]], q["idx"], q["struct"]; return e, digest(b"p", raw(e[1]), raw(e[2]), H[e[3]])
    if "sort" in o: return ("sort",), digest(b"o", L[o["sort"]])
    fail("unknown expression " + str(o)[:100])


def read_export(path):
    """fills the tables above. Returns the SHA-256 of the bytes that were read"""
    own = hashlib.sha256()
    with open(path, "rb") as f:
        for line in f:
            own.update(line); o = json.loads(line)
            if "ie" in o:
                if o["ie"] != len(E): fail("the terms of the export are not in order")
                e, h = expression(o); E.append(e); H.append(h)
            elif "in" in o:
                if o["in"] != len(N): fail("the names of the export are not in order")
                if "str" in o: q = o["str"]; s = q["str"]; s = s if PLAIN.fullmatch(s) else f"«{s!r}»"      # so two names never print alike, and no name looks like a term
                else: q = o["num"]; s = str(q["i"])
                N.append((N[q["pre"]] + "." if q["pre"] else "") + s)
            elif "il" in o:
                if o["il"] != len(L): fail("the levels of the export are not in order")
                k = next(k for k in o if k != "il"); v = o[k]; L.append(digest(raw(k), raw(N[v])) if k == "param" else digest(raw(k), *[L[x] for x in (v if isinstance(v, list) else [v])]))
            elif "meta" not in o:
                k = next(iter(o)); v = o[k]
                if k in ("def", "thm", "opaque"): declare(N[v["name"]], k, v["type"], v["value"])
                elif k in ("axiom", "quot"):
                    declare(N[v["name"]], k, v["type"], None)
                    if k == "axiom": AXIOM.append(N[v["name"]])
                elif k == "inductive":
                    block = [(N[q["name"]], q["type"]) for g in ("types", "ctors", "recs") for q in v[g]]
                    for n, t in block: declare(n, k, t, None); BLOCK[n] = block
                else: fail(f"unknown declaration {k}")
    return own.hexdigest()


def spine(i):
    """the head of an application and its arguments"""
    s = []
    while E[i][0] == "app": s.append(E[i][2]); i = E[i][1]
    return E[i], s[::-1]


def show(i, env=()):
    """a term as text. #0, #1, ... are the bound variables, a name cannot look like one"""
    e = E[i]; k = e[0]
    if k == "app":
        s = []
        while E[i][0] == "app": s.append(show(E[i][2], env)); i = E[i][1]
        return "(" + " ".join([show(i, env)] + s[::-1]) + ")"
    if k == "const": return e[1]
    if k == "bvar": return env[-1 - e[1]] if e[1] < len(env) else fail("a loose variable")
    if k in ("lam", "forallE"): v = f"#{len(env)}"; return f"({'fun' if k == 'lam' else 'forall'} {v} : {show(e[1], env)}, {show(e[2], env + (v,))})"
    if k == "nat": return str(e[1])
    if k == "proj": return f"«{show(e[3], env)}.{e[1]}.{e[2]}»"
    return f"«{k}»"


def constants(i, seen, out):
    """adds the constants of a term to `out`"""
    todo = [i]
    while todo:
        i = todo.pop()
        if i in seen: continue
        seen.add(i); e = E[i]; k = e[0]
        if k in ("const", "proj"): out.add(e[1])
        todo += e[1:3] if k in ("app", "lam", "forallE") else e[1:4] if k == "letE" else e[3:] if k == "proj" else ()


def closure(i):
    """every constant that a statement needs, with the digest of its definition"""
    found, todo, seen = {}, set(), set(); constants(i, seen, todo)
    while todo:
        n = todo.pop()
        if n not in C: fail(f"{n} is not in the export")
        k, t, v = C[n]; value = v is not None and k != "thm"; found[n] = digest(raw(k), H[t], H[v] if value else b"-"); new = set(); constants(t, seen, new)
        if value: constants(v, seen, new)
        todo |= new - found.keys()
    return found


# ------------------------------------------------------------------ values in the kernel and in the text

def number(i):
    """exact value of a closed numeral. Types and instances are arguments too, and each has to be the standard one: a file can define an
    instance of its own, in which 42 / 1 is any number"""
    e, s = spine(i)
    if e[0] == "nat" and not s: return F(e[1])
    name = e[1] if e[0] == "const" else None; given = [show(x) for x in s] if name in ("OfNat.ofNat", "Nat.cast", "Neg.neg", "HDiv.hDiv") else []
    if name == "OfNat.ofNat" and len(s) == 3 and E[s[1]][0] == "nat" and given in ([t, given[1], f"({f} {given[1]})"] for t, f in (("Nat", "instOfNatNat"), ("Int", "instOfNat"))): return F(E[s[1]][1])
    if name == "Nat.cast" and len(s) == 3 and given[:2] == ["Rat", "Rat.instNatCast"]: return number(s[2])
    if name == "Neg.neg" and len(s) == 3 and given[:2] == ["Int", "Int.instNegInt"]: return -number(s[2])
    if name == "HDiv.hDiv" and len(s) == 6 and given[:4] == ["Rat", "Rat", "Rat", "(instHDiv Rat Rat.instDiv)"]: a, b = number(s[4]), number(s[5])
    elif name == "mkRat" and len(s) == 2: a, b = number(s[0]), number(s[1])
    else: fail("not a numeral with the standard instances: " + show(i)[:300])
    return a / b if b else fail("a denominator is 0")


def tree(i, env=None):
    """a definition of model data: numbers, names, lists [..], and tuples (constructor, field, ...). Any other term is an error"""
    def at(i, env):                                                  # Lean writes a list of 64 or more elements with `let`
        while E[i][0] in ("letE", "bvar"):
            e = E[i]
            if e[0] == "letE": i, env = e[3], (e[2], env, env); continue
            for _ in range(e[1]): env = env and env[2]
            if not env: fail("a loose variable")
            i, env = env[:2]
        return i, env
    out, rest = [], False
    while True:
        i, env = at(i, env); e, s = spine(i); name = e[1] if e[0] == "const" else ""
        if name == "List.cons" and len(s) == 3: out.append(tree(s[1], env)); rest = True; i = s[2]; continue
        if name == "List.nil" and len(s) == 1: return out
        if rest: fail("a list without an end")
        if e[0] == "nat" and not s: return e[1]
        if name.startswith("Cert.") and not s: return name[5:]
        if name == "OfNat.ofNat": return int(number(i))              # the default 0 of a field
        if name == "List.flatten" and len(s) == 2: return ("flatten", tree(s[1], env))
        kind = name[7:-3] if name.startswith("Excert.") and name.endswith(".mk") else ""
        if kind in FIELDS and len(s) == len(FIELDS[kind]): return (kind, *[tree(x, env) for x in s])
        fail("a term that is no model data: " + show(i)[:200] if env is None else "a term that is no model data")


TOKEN = re.compile(r"\s*(?:nat_lit (0x[0-9a-f]+|[0-9]+)|([A-Za-z]\w*(?:\.\w+)*)|(:=|[\[\]{}⟨⟩,]))")


def text_tree(s, kind):
    """the same tree from the text of a definition"""
    s = s.strip(); t, k = [], 0
    while k < len(s):
        m = TOKEN.match(s, k)
        if not m: fail(f"the text of a definition holds {s[k:k + 60]!r}")
        t.append(int(m[1], 0) if m[1] else m[2] or m[3]); k = m.end()
    t.reverse()

    def take(want=None):
        v = t.pop() if t else None
        if v is None or (want is not None and v != want): fail(f"the text of a definition holds {v!r}" + (f" and not {want!r}" if want else ""))
        return v

    def items(end, one):
        out = []
        if t and t[-1] == end: take(); return out
        while True:
            out.append(one()); v = take()
            if v == end: return out
            if v != ",": fail(f"the text of a definition holds {v!r}")

    def one():
        v = take()
        if v == "[": return items("]", one)
        if v == "⟨": f = items("⟩", one); return ("RowBlock", *f)
        if v == "{":
            def field(): k = take(); take(":="); return k, one()
            f = items("}", field); d = dict(f)
            if len(d) != len(f) or not d.keys() <= set(FIELDS[kind]): fail("the fields of a group")
            return (kind, *[d.get(k, [] if k in LISTS else 0) for k in FIELDS[kind]])
        if v == "List.flatten": return ("flatten", one())
        if isinstance(v, str) and not re.match(r"[A-Za-z]", v): fail(f"the text of a definition holds {v!r}")
        return v
    out = one()
    if t: fail("text behind a definition")
    return out


def text_number(s):
    """value of `mkRat (-5) 7` or of the quotient that defines eps"""
    m = re.fullmatch(r"mkRat (?:\((-[0-9]+)\)|([0-9]+)) ([0-9]+)|\(\(([0-9]+) : Nat\) : Rat\) / \(\(([0-9]+) : Nat\) : Rat\)", s)
    if not m or not int(m[3] or m[5]): fail(f"not a number in the text: {s[:100]}")
    return F(int(m[1] or m[2] or m[4]), int(m[3] or m[5]))


def text_definitions(t):
    """name -> (type, value) behind `namespace Cert`"""
    if "\nnamespace Cert\n" not in t: fail("the Lean file has no `namespace Cert`")
    out, stop = {}, r"(?:noncomputable |def |theorem |abbrev |set_option |open |end |#|/-|--)"
    for m in re.finditer(rf"^(?:noncomputable )?def (\w+) : (.*(?:\n(?!{stop}|\n).*)*)", t[t.index("\nnamespace Cert\n"):], re.M):
        if m[1] in out: fail(f"the text defines {m[1]} twice")
        kind, eq, value = m[2].partition(" := ")
        out[m[1]] = (kind, value) if eq and "\n" not in kind else tuple(m[2].split("\n", 1))      # `def M : Model where` has its fields on the next lines
    return out


# ------------------------------------------------------------------ the check

def size(t):
    """number of the leaves of a tree, and bits of its numbers"""
    n = bits = 0; todo = [t]
    while todo:
        t = todo.pop()
        if isinstance(t, (list, tuple)): todo += t
        else: n += 1; bits += t.bit_length() if isinstance(t, int) else 0
    return n, bits


def run(a, r):
    bad = []

    def need(ok, what):
        print(("  ok    " if ok else "  WRONG ") + what)
        if not ok: bad.append(what)

    with open(a.lean, "rb") as f: b = f.read()
    r.update(lean=a.lean, lean_sha256=hashlib.sha256(b).hexdigest(), export_sha256=read_export(a.export)); print(f"{a.export}: {len(E)} terms, {len(C)} constants\n  export_sha256 {r['export_sha256']}\n  lean_sha256 {r['lean_sha256']}")
    final = next((k for k in WANT if k in C), None)
    if final is None or C[final][0] != "thm": fail("no final theorem: the export holds none of " + ", ".join(WANT))
    statement, numbers, library = WANT[final]; library, inductive = a.library_hash or library, a.inductive_hash or INDUCTIVE; r["theorem"] = final; print("  final theorem", final)
    got = r["statement"] = re.sub(r"\(forall #\d+ : Nat, Rat\)", "(Nat to Rat)", show(C[final][1])); print("  statement:", got[:2000]); need(got == statement, "the statement is the known one, about `Excert.LP.Feasible` and `Excert.LP.obj` of `Cert.lp`")
    if bad: fail("another statement")
    # the definitions behind the statement
    found = closure(C[final][1]); outer = sorted(n for n in found if not n.startswith("Cert.")); inner = sorted(n[5:] for n in found if n.startswith("Cert."))
    hashed = r["library_hash"] = hashlib.sha256(b"".join(raw(n) + b" " + found[n] for n in outer)).hexdigest(); r["constants_outside"] = len(outer)
    print(f"  the statement needs {len(outer)} constants outside Cert ({sum(n.startswith('Excert.') for n in outer)} of Excert), and in Cert: {' '.join(sorted({re.sub('[0-9]+$', '*', n) for n in inner}))}")
    need(hashed == library, f"library hash {hashed}" + ("" if hashed == library else f", and not {library}"))
    blocks = {q for n in outer if n in BLOCK for q in BLOCK[n]}; kinds = r["inductive_hash"] = hashlib.sha256(b"".join(raw(n) + b" " + H[t] for n, t in sorted(blocks))).hexdigest()
    need(kinds == inductive, f"inductive hash {kinds}" + ("" if kinds == inductive else f", and not {inductive}"))
    wrong = [n for n in inner if C["Cert." + n][0] != "def" or not (DATA.fullmatch(n) or n in ("M", "lp") + numbers)]; need(not wrong, "every definition of Cert in the statement has a known role" + (f". Not: {wrong[:5]}" if wrong else ""))
    term = lambda n: C["Cert." + n][2] if "Cert." + n in C and C["Cert." + n][0] == "def" else fail(f"Cert.{n} is not a definition of the export")
    v = show(term("lp")); need(v == "(Excert.Model.toLP Cert.M)", f"Cert.lp = {v[:120]}")
    # the model of the kernel against the text
    text = text_definitions(b.decode("utf-8")); names = [n for n in inner if DATA.fullmatch(n)]; count = bits = 0; wrong = []
    for n in names:
        kernel = tree(term(n)); written = text_tree(text[n][1], text[n][0]) if n in text else None; q = size(kernel); count += q[0]; bits += q[1]
        if kernel != written: wrong.append(n)
    need(not wrong, f"{len(names)} definitions of model data with {count} numbers and references ({bits} bits): the kernel holds what the text says" + (f". Not equal: {wrong[:5]}" if wrong else ""))
    m = re.fullmatch("".join(rf"  {k} := nat_lit ([0-9]+)\n" for k in WIDTHS) + r"  off := (.*)\n  rows := rowGroups\.flatMap RowGroup\.rows\n  cols := colGroups\.flatMap ColGroup\.cols", text.get("M", ("", ""))[1])
    if not m: fail("the text of `def M` is not the one of the layout with groups")
    e, s = spine(term("M"))
    if e != ("const", "Excert.Model.mk") or len(s) != len(WIDTHS) + 3: fail("Cert.M is not `Excert.Model.mk` of its fields: " + show(term("M"))[:300])
    need([E[x] for x in s[:10]] == [("nat", int(v)) for v in m.groups()[:10]], "Cert.M: " + " ".join(f"{k}={v}" for k, v in zip(WIDTHS, m.groups())))
    v = number(s[10]); need(v == text_number(m[11]), f"offset of Cert.M: {v}")
    lists = [show(x) for x in s[11:]]; need(lists == list(FLAT), "lists of Cert.M: " + "; ".join(x[:200] for x in lists))
    for n in numbers:
        v = number(term(n)); r[n] = str(v); t = str(v); need(n in text and text_number(text[n][1]) == v, f"{n} = {t[:150]}{'...' if len(t) > 150 else ''}")
    r["axioms"] = AXIOM; wrong = [n for n in AXIOM if AXIOMS.get(n) != H[C[n][1]].hex()]; need(not wrong, f"axioms of the export: {AXIOM}" + (f". Not a standard axiom: {wrong[:5]}" if wrong else ""))
    if bad: fail(bad[0])


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument("export"); p.add_argument("file", nargs="?"); p.add_argument("--lean", metavar="FILE.lean")
    p.add_argument("--library-hash", metavar="H", help="instead of the pinned one of the theorem"); p.add_argument("--inductive-hash", metavar="H", help="instead of the pinned one"); p.add_argument("--json", metavar="F"); a = p.parse_args()
    if bool(a.file) == bool(a.lean): p.error("one Lean file is needed")
    a.lean = a.lean or a.file; r = dict(export=a.export, ok=False); code = 1
    try: run(a, r); r["ok"] = True; code = 0
    except Wrong as e: r["reason"] = str(e); print("  WRONG", r["reason"][:1000])
    except OSError as e: r["reason"] = str(e); print("  CANNOT READ", e); code = 2
    except (KeyError, IndexError, TypeError, ValueError, AttributeError, StopIteration, RecursionError, OverflowError) as e: r["reason"] = f"damaged input: {type(e).__name__}: {e}"[:1000]; print("  WRONG", r["reason"])
    if a.json:
        with open(a.json, "w") as f: json.dump(r, f, indent=1)
    print("STATEMENT CHECK:", "PASS" if r["ok"] else "FAIL"); return code


if __name__ == "__main__": sys.exit(main())
