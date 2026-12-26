#!/usr/bin/env python3
"""Recomputes the numbers of the exact-certificate paper from the records in data/ and compares them with
the numbers printed in the paper, data/expected.json.

usage: python3 check.py [-v]        Python 3.8+, standard library only. Exit code 0 only if everything matches.

What it proves by itself: the arithmetic from the exact bounds to the gaps, in fractions, and the infeasibility of the two rows of 288_22_8.
What it only compares: the recorded results of the GMP programs, of the binding check and of the Lean checkers. It runs neither of them, and
the LPs, the vectors and the Lean files are not here. -v prints every comparison."""

import hashlib, json, math, os, sys
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
load = lambda name: json.load(open(os.path.join(HERE, "data", name), encoding="utf-8"))
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
CERT = {r["certificate"]: r for r in load("certificates.json")["rows"]}
MONO = {r["lp"]: r for r in load("lean_monolithic.json")["rows"]}
SHARD = {r["lp"]: r for r in load("lean_sharded.json")["rows"]}
PARSE = {r["lp"]: r for r in load("parse_agreement.json")["rows"]}
CLEAN = {r["lp"]: r for r in load("clean_machine.json")["rows"]}
E2E = {r["lp"]: r for r in load("end_to_end.json")["rows"]}
FARKAS, PINS = load("farkas.json"), load("pins.json")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = ("lean", "leanchecker", "nanoda", "con-leche")
bad = []


def need(ok, what):
    if not ok:
        bad.append(what)


def gap_ppm(P, D):
    """(P - D) / |D| in parts per million, exact. The absolute gap times 10^6 if D = 0"""
    return (P - D) * 10**6 / (abs(D) or 1)


def up3(x):
    """three significant figures, rounded up, so that the printed gap is a valid bound"""
    if x == 0:
        return "0"
    with localcontext() as c:
        c.prec, c.rounding = 60, ROUND_CEILING
        v = Decimal(x.numerator) / Decimal(x.denominator)
        q = v.quantize(Decimal(10) ** (v.adjusted() - 2), rounding=ROUND_CEILING)
    return f"{q:.2e}" if q.adjusted() < -4 else format(q, "f")


def certificates(V):
    for name, r in CERT.items():
        eps, P, D0, norm1 = (F(r[k]) for k in ("eps", "P", "D0", "norm1"))
        D = D0 - eps * norm1
        g = gap_ppm(P, D)
        need(D <= P, f"{name}: lower bound above upper bound")
        need(
            r["row_sign_failures"] == r["column_sign_failures"] == r["bound_violations"] == r["rows_over_eps"] == 0,
            f"{name}: a violation in a GMP record",
        )
        need(
            r["gmp"]["primal"]["status"] == "PRIMAL_FEASIBLE"
            and r["gmp"]["dual"]["status"] == "LOWER_BOUND"
            and r["gmp"]["primal"]["exit"] == r["gmp"]["dual"]["exit"] == 0,
            f"{name}: GMP verdict",
        )
        p = PARSE[r["lp"]]
        need(
            all(p[k] == r[k] for k in ("rows", "columns", "nonzeros", "fingerprint", "canonical_dump_sha256")),
            f"{name}: size or dump differs from the parse record",
        )
        c = r["lean_endpoints"]["claims"]
        need(
            F(c["P"]) >= P
            and F(c["D"]) <= D
            and gap_ppm(F(c["P"]), F(c["D"])) <= F(c["k_ppm"])
            and r["lean_endpoints"]["exit"] == 0,
            f"{name}: the endpoints theorem does not enclose the bounds",
        )
        V[f"gap|{name}"], V[f"P=D|{name}"], V[f"eps|{name}"], V[f"P|{name}"] = g, P == D, eps, P
        V[f"D0|{name}"], V[f"D|{name}"] = D0, D
        for k in ("primal", "dual"):
            V[f"gmp s|{name}|{k}"] = r["gmp"][k]["seconds"]
        for k in ("rows", "columns", "nonzeros", "primal_stage", "split"):
            V[f"{k}|{name}"] = r.get(k)
    feasible = [n for n in CERT if not n.startswith("288")]
    V["count|feasible LPs certified at eps 0 below 1 ppm"] = sum(CERT[n]["eps"] == "0" and V[f"gap|{n}"] < 1 for n in feasible)
    V["count|feasible LPs with P = D"] = sum(V[f"P=D|{n}"] for n in feasible)
    V["count|LPs"] = len({r["lp"] for r in CERT.values()})


def lean(V):
    """the Lean records speak about the same LP and the same bounds as the certificates"""
    for table, mode in ((MONO, "monolithic"), (SHARD, "sharded")):
        for n, r in table.items():
            c, q, tag = CERT[n], r["claims"], f"{mode} {n}"
            P, D = F(q["P"]), F(q["D"])
            need(
                F(r["eps"]) == F(c["eps"]) and P == F(c["P"]) and D == F(c["D0"]) - F(c["eps"]) * F(c["norm1"]),
                f"{tag}: bounds of the theorem differ from the certificate",
            )
            need(gap_ppm(P, D) <= F(q["k_ppm"]), f"{tag}: the gap is above the ceiling of the theorem")
            need(
                (r["mps_sha256"], r["canonical_dump_sha256"], r["entries"], r["rows"], r["columns"])
                == (c["mps_sha256"], c["canonical_dump_sha256"], c["nonzeros"], c["rows"], c["columns"]),
                f"{tag}: another model",
            )
            need(
                {"certified", "gap_ppm"} <= set(r["axioms"])
                and all(set(a.split(", ")) <= AXIOMS for a in r["axioms"].values())
                and ("optimal" in r["axioms"]) == (P == D),
                f"{tag}: axioms or theorems",
            )
            V[f"lean ceiling|{mode}|{n}"], V[f"entries|{mode}|{n}"], V[f"MB|{mode}|{n}"] = (
                F(q["k_ppm"]),
                r["entries"],
                r["bytes"] / 1e6,
            )
    for n, r in MONO.items():
        b = r["binding"]
        need(
            b["exit"] == 0 and all(b[k] == r[k] for k in ("entries", "rows", "columns", "mps_sha256", "canonical_dump_sha256")),
            f"{n}: binding",
        )
        s = r["statement_check"]
        need(
            s["ok"]
            and s["theorem"] == "Cert.certified"
            and set(s["axioms"]) == AXIOMS
            and s["library_hash"] == PINS["statement_check_pins"]["library_hash"]
            and all(F(s[k]) == F(q) for k, q in (("P", r["claims"]["P"]), ("D", r["claims"]["D"]), ("eps", r["eps"]))),
            f"{n}: statement in the kernel export",
        )
        need(
            s["inductive_hash"] in (None, PINS["statement_check_pins"]["inductive_hash"])
            and s["lean_sha256"] in (None, r["certificate_sha256"]),
            f"{n}: digests of the statement check",
        )
        for k in CHECKERS + ("leanexport",):
            x = r["checkers"][k]
            V[f"checker|monolithic|{n}|{k}"] = "pass" if x["exit"] == 0 else f"exit {x['exit']}"
            V[f"checker s|monolithic|{n}|{k}"], V[f"checker MiB|monolithic|{n}|{k}"] = (
                x["seconds"],
                x["peak_kb"] / 1024 if "peak_kb" in x else x["peak_mib"],
            )
        need(r["checkers"]["con-leche"]["exit"] != 0 or r["checkers"]["con-leche"]["declarations"] > 0, f"{n}: con-leche")
        V[f"binding s|monolithic|{n}"] = b["seconds"]
        V[f"declarations|monolithic|{n}|con-leche"] = r["checkers"]["con-leche"].get("declarations")
    for n, r in SHARD.items():
        m = r["modules"]
        text = "".join(f"{x[1]}  {x[0]}.lean\n" for x in sorted(m))
        need(hashlib.sha256(text.encode()).hexdigest() == r["modules_sha256"], f"{n}: digest of the modules")
        pin = {x[0]: x[1] for x in m}
        need(
            pin["ExcertShard"] == PINS["sources"]["ExcertShard.lean"]
            and pin["ExcertCore"] == PINS["module_ExcertCore"]["sha256"],
            f"{n}: library modules",
        )
        need(len(m) == r["module_count"] and r["binding"]["bound"], f"{n}: modules or binding")
        for k, at in (("lean", 2), ("leanchecker", 6)):
            s = r["steps"][k]
            need(s["ok"] and not any(x[at] for x in m) and s["processes"] == len(m), f"{n}: {k}")
            need(
                abs(sum(x[at + 2] for x in m) - s["cpu_seconds"]) < 0.06
                and max(x[at + 3] for x in m) == s["peak_rss_mib"]
                and max(x[at + 1] for x in m) == s["longest"][1],
                f"{n}: totals of {k}",
            )
        for k, s in r["steps"].items():
            need(s["ok"] and (k not in ("nanoda", "con-leche") or s["declarations"] > 0), f"{n}: {k}")
            V[f"checker|sharded|{n}|{k}"] = "pass"
            V[f"declarations|sharded|{n}|{k}"] = s.get("declarations")
            (
                V[f"checker s|sharded|{n}|{k}"],
                V[f"checker MiB|sharded|{n}|{k}"],
                V[f"checker cpu s|sharded|{n}|{k}"],
                V[f"checker private MiB|sharded|{n}|{k}"],
            ) = s["seconds"], s["peak_rss_mib"], s["cpu_seconds"], s["own_mib_all_processes"]
        V[f"modules|{n}"] = len(m)
        V[f"binding s|sharded|{n}"], V[f"binding GiB|sharded|{n}"] = (
            r["binding"]["seconds"],
            (r["binding"]["peak_kb"] or 0) / 2**20,
        )
        if "statement_check" in r:
            need(
                all(r["statement_check"][k] == PINS["statement_check_pins"][k] for k in ("library_hash", "inductive_hash"))
                and r["statement_check"]["result"].endswith("PASS"),
                f"{n}: statement in the kernel export",
            )
    for k in ("lean", "leanchecker"):
        V[f"local run s|dlr1|{k}"], V[f"local run MiB|dlr1|{k}"] = (
            SHARD["dlr1"]["local_run"][k]["seconds"],
            SHARD["dlr1"]["local_run"][k]["peak_rss_mib"],
        )
    proved = {n for n, r in MONO.items() if r["checkers"]["lean"]["exit"] == 0} | set(SHARD)
    V["count|LPs with a full-model Lean proof"] = len(proved)
    V["count|feasible LPs with a full-model Lean proof"] = len(proved - {"288_22_8"})
    for n in CERT:
        if n in MONO or n in SHARD:
            V[f"lean tier|{n}"] = max(
                sum(V.get(f"checker|{m}|{n}|{k}") == "pass" for k in CHECKERS) for m in ("monolithic", "sharded")
            )
    for k in CHECKERS:
        V[f"largest accepted|{k}"] = max(
            (r["entries"], n)
            for m, t in (("monolithic", MONO), ("sharded", SHARD))
            for n, r in t.items()
            if V.get(f"checker|{m}|{n}|{k}") == "pass"
        )[1]
    hard = [n for n, r in MONO.items() if r["statement_check"]["inductive_hash"]] + ["dlr1"]
    V["count|statement check"], V["count|statement check with the inductive digest"] = len(MONO) + 1, len(hard)
    for n in ("nug20", "netlarge6"):
        V[f"entries ratio|288_22_8 to {n}"] = SHARD["288_22_8"]["entries"] / MONO[n]["entries"]
    for m, n, k in (
        ("sharded", "288_22_8", "lean"),
        ("sharded", "288_22_8", "leanchecker"),
        ("sharded", "dlr1", "nanoda"),
        ("monolithic", "cont1_l", "lean"),
        ("monolithic", "cont1_l", "leanchecker"),
        ("monolithic", "netlarge1", "con-leche"),
        ("monolithic", "netlarge6", "con-leche"),
    ):
        V[f"GiB|{k}|{n}"], V[f"minutes|{k}|{n}"] = V[f"checker MiB|{m}|{n}|{k}"] / 1024, V[f"checker s|{m}|{n}|{k}"] / 60
    V["speed ratio|netlarge6 to 288_22_8"] = (
        MONO["netlarge6"]["checkers"]["lean"]["seconds"] / SHARD["288_22_8"]["steps"]["lean"]["seconds"]
    )


def farkas(V):
    """288_22_8 has no plan: row c8966665 minus row c4560772 has only zero coefficients, but its sides ask for 0 >= 10^-13"""
    r, y = FARKAS["rows"], FARKAS["multipliers"]
    low, high = "c8966665", "c4560772"
    need(r[low]["type"] == "G" and r[high]["type"] == "L" and y[low] > 0 > y[high], "Farkas: signs of the multipliers")
    columns = set(r[low]["entries"]) | set(r[high]["entries"])
    need(
        all(y[low] * F(r[low]["entries"].get(j, "0")) + y[high] * F(r[high]["entries"].get(j, "0")) == 0 for j in columns),
        "Farkas: the combination of the rows is not zero",
    )
    value, norm1 = y[low] * F(r[low]["rhs"]) + y[high] * F(r[high]["rhs"]), abs(y[low]) + abs(y[high])
    need(value > 0, "Farkas: no contradiction")
    c = FARKAS["claims"]
    need((value, F(norm1), value / norm1) == (F(c["farkas_value"]), F(c["norm1"]), F(c["eps_min"])), "Farkas: claims")
    need(
        FARKAS["gmp"]["status"] == "INFEASIBLE"
        and FARKAS["mps_sha256"] == CERT["288_22_8"]["mps_sha256"]
        and all(x["exit"] == 0 for x in FARKAS["clean_machine"].values())
        and all(set(a.split(", ")) <= AXIOMS for a in FARKAS["lean"]["axioms"].values()),
        "Farkas: records",
    )
    a, b = float(r[low]["rhs"]), float(r[high]["rhs"])
    V["farkas|eps_min"], V["farkas|entries"], V["farkas|binary64 steps between the sides"] = (
        value / norm1,
        sum(len(x["entries"]) for x in r.values()),
        round((a - b) / 2.0 ** (math.frexp(b)[1] - 53)),
    )
    V["farkas|relative difference"] = float(value / F(r[high]["rhs"]))
    V["gmp s|288_22_8_farkas|dual"] = FARKAS["gmp"]["seconds"]
    for k, x in FARKAS["clean_machine"].items():
        V[f"clean s|farkas|{k}"], V[f"clean MiB|farkas|{k}"] = x["seconds"], x["peak_mib"]
    need(all(F(r["eps"]) >= value / norm1 for n, r in CERT.items() if r["lp"] == "288_22_8"), "a plan of 288_22_8 below eps_min")
    V["least eps with a plan|288_22_8"] = min(F(r["eps"]) for r in CERT.values() if r["lp"] == "288_22_8")


def end_to_end(V):
    for n, r in E2E.items():
        s, late, h, m, d = (r[k] for k in ("soplex_600", "soplex_solved_within_1800", "highs_best", "mw_pdhg", "highs_default"))
        c = CERT[n]
        V[f"soplex|{n}"] = "solved" if s["solved"] else s["how"]
        V[f"soplex s|{n}"], V[f"soplex GiB|{n}"] = s["sec"], s["peak_gib"]
        if late:
            V[f"soplex 1800 s|{n}"] = late["seconds"]
        for k, x in (("highs", h), ("mw", m)):
            if x and x.get("solved"):
                V[f"{k} s|{n}"], V[f"{k} solver s|{n}"], V[f"{k} excert s|{n}"], V[f"{k} gap|{n}"] = (
                    x["sec"],
                    x["solver_sec"],
                    x["excert_sec"],
                    F(x["gap_ppm"]),
                )
                need(abs(x["sec"] - x["solver_sec"] - x["excert_sec"]) < 1e-6, f"{n}: sum of the {k} route")
        if r["soplex_optimum"]:
            x = F(r["soplex_optimum"])
            D = F(c["D0"]) - F(c["eps"]) * F(c["norm1"])
            need(
                D <= x <= F(c["P"]) and r["gmp_accepts_soplex_vectors"], f"{n}: the optimum of SoPlex is outside the certificate"
            )
            V[f"soplex optimum|{n}"] = x
            V[f"soplex optimum above D|{n}"], V[f"soplex optimum below P|{n}"] = (
                float((x - D) / abs(x)),
                float((F(c["P"]) - x) / abs(x)),
            )
        if d and d["excert_s"] is not None:
            V[f"highs default s|{n}"], V[f"highs default cpu s|{n}"] = (
                d["solver_s"] + d["excert_s"],
                d["solver_cpu_s"] + d["excert_cpu_s"],
            )
        if late:
            V[f"soplex cpu s|{n}"] = late["cpu_s"]
    ok = lambda k: [n for n, r in E2E.items() if (r[k] or {}).get("solved") and F(r[k].get("gap_ppm") or 0) < 1]
    first = [n for n, r in E2E.items() if r["soplex_600"]["solved"]]
    default = [n for n in E2E if f"highs default s|{n}" in V and F(E2E[n]["highs_default"]["gap_ppm"]) == 0]
    (
        V["count|soplex 600 s"],
        V["count|soplex 1800 s"],
        V["count|highs best"],
        V["count|highs best with P = D"],
        V["count|highs default with P = D"],
    ) = (
        len(first),
        sum(r["soplex_solved_within_1800"] is not None for r in E2E.values()),
        len(ok("highs_best")),
        sum(E2E[n]["highs_best"]["exact_optimum"] for n in ok("highs_best")),
        len(default),
    )
    V["count|mw"], V["count|mw within 600 s"] = len(ok("mw_pdhg")), sum(E2E[n]["mw_pdhg"]["sec"] <= 600 for n in ok("mw_pdhg"))
    either = set(default) | set(first)
    soplex_s = {n: E2E[n]["soplex_600"]["sec"] if n in first else math.inf for n in either}
    wins = sum(V.get(f"highs default s|{n}", math.inf) < soplex_s[n] for n in either)
    V["wins|highs default to soplex"] = f"{wins}-{len(either) - wins}"
    V["count|soplex optimum equal to a certificate with P = D"] = sum(
        V.get(f"soplex optimum|{n}") == F(CERT[n]["P"]) and V[f"P=D|{n}"] for n in E2E
    )
    V["scan s"], V["scan GiB"] = E2E["288_22_8"]["scan"]["sec"], E2E["288_22_8"]["scan"]["excert_peak_gib"]


def clean_machine(V):
    for n, r in CLEAN.items():
        for k, x in r.items():
            if isinstance(x, dict):
                need(x["exit"] == 0, f"clean machine, {n}: {k}")
                V[f"clean s|{n}|{k}"], V[f"clean MiB|{n}|{k}"] = x["seconds"], x["peak_mib"]
        if "certificate_byte_identical" in r:
            need(r["certificate_byte_identical"] and r["statement_check"], f"clean machine, {n}: certificate")


def same(value, printed):
    """the value rounds to the printed text. The printed text sets the number of digits. Gaps in ppm are rounded up"""
    if value is None:
        return False
    if isinstance(value, (str, bool)):
        return str(value) == printed
    if printed.startswith("up "):
        return Decimal(up3(value)) == Decimal(printed[3:])
    if printed.startswith("cut "):
        shown = F(printed[4:].replace(",", ""))
        digits = len(printed.split(".")[1]) if "." in printed else 0
        return abs(shown) <= abs(value) < abs(shown) + F(1, 10**digits) and shown * value >= 0
    s = printed.replace(",", "")
    if "/" in s:
        return value == F(s)
    if "e" in s:
        k = len(s.split("e")[0].split(".")[1]) if "." in s else 0
        return f"{float(value):.{k}e}" == f"{float(s):.{k}e}"
    return f"{float(value) if not isinstance(value, int) else value:.{len(s.split('.')[1]) if '.' in s else 0}f}" == s


def compute():
    V = {}
    for part in (certificates, lean, farkas, end_to_end, clean_machine):
        part(V)
    return V


def main():
    verbose = "-v" in sys.argv[1:]
    V = compute()
    expected = load("expected.json")
    failed = len(bad)
    print("records     " + ("ok, they agree with each other" if not bad else "FAIL " + "; ".join(bad)))
    show = lambda v: str(v) if not isinstance(v, F) else up3(v) + " (rounded up)" if v else "0"
    for part in expected["parts"]:
        wrong = 0
        for name, printed in part["claims"].items():
            ok = same(V.get(name), printed)
            wrong += not ok
            if verbose or not ok:
                print(f"  {'ok  ' if ok else 'FAIL'} {name}: paper {printed}, data {show(V.get(name))[:120]}")
        failed += wrong
        print(f"{len(part['claims']) - wrong:4d} of {len(part['claims']):4d} match   {part['where']}")
    print("\nExact gaps and the recorded Lean checkers (m = monolithic file, s = sharded modules)")
    for n in CERT:
        q = []
        for m, t in (("m", MONO), ("s", SHARD)):
            if n in t:
                q.append(
                    m
                    + ": "
                    + ", ".join(
                        f"{k} {V.get('checker|' + ('monolithic' if m == 'm' else 'sharded') + f'|{n}|{k}', 'not run')}"
                        for k in CHECKERS
                    )
                )
        print(
            f"  {n:22s} eps {up3(V[f'eps|{n}']):>8s}  gap {'P = D' if V[f'P=D|{n}'] else up3(V[f'gap|{n}']) + ' ppm':>14s}  {'; '.join(q) or 'endpoints theorem only'}"
        )
    print(f"  288_22_8 with eps < {V['farkas|eps_min']}: no plan, from two rows with {V['farkas|entries']} entries")
    print(f"\n{'ALL MATCH' if not failed else f'{failed} PROBLEMS'}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
