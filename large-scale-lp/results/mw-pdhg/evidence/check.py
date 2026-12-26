#!/usr/bin/env python3
"""Recomputes the numbers of the MW-PDHG paper from the per-run records in data/ and compares them with the
numbers printed in the paper, data/expected.json.

usage: python3 check.py [-v]        Python 3.8+, standard library only. Exit code 0 only if everything matches.

Nothing here solves an LP. The program takes the recorded residuals, iteration counts and seconds of each run, derives the four
verdicts and the total time again, and computes every aggregate from them. -v prints every comparison."""

import json, math, os, sys
from statistics import median

HERE = os.path.dirname(os.path.abspath(__file__))
load = lambda name: json.load(open(os.path.join(HERE, "data", name), encoding="utf-8"))
MW, BASE = ("diag64", "mixed", "scalar64"), ("cuopt_pdlp", "cupdlpx", "hpr_pslp", "hpr_default")
CONFIGS, TOLS, RULES = MW + BASE, ("1e-6", "1e-8"), ("claimed", "strict", "either", "primal")
INF = math.inf

LP = {r["lp"]: r for r in load("lps.json")["rows"]}
PREP = {r["lp"]: r for r in load("prep.json")["rows"]}
RUNS = {(r["lp"], r["config"], r["tol"]): r for r in load("runs.json")["rows"]}
BARRIER = {r["lp"]: r for r in load("barrier.json")["rows"]}


# ---- verdicts and times of one run


def error(k):
    return max(k["pr_rel"], k["du_rel"], k["gap_rel"]) if k else INF


def verdicts(lp, tol, claimed, r):
    """claimed: the solver says so. The other three rules also need the claim.
    strict: KKT error on the original LP with reduced costs c - A'y. either: that, or the same error with the solver's own reduced costs.
    primal: primal residual, and an objective close to the reference optimum."""
    v, k, P = float(tol), r.get("kkt"), LP[lp]["ref_P"]
    strict = claimed and error(k) <= v
    return dict(
        claimed=claimed,
        strict=strict,
        either=claimed and (strict or error(r.get("kkt_reduced_cost")) <= v),
        primal=bool(claimed and k and k["pr_rel"] <= v and abs(k["P"] - P) <= v * (1 + 2 * abs(P))),
    )


def prep_seconds(lp, second_presolve):
    """seconds of the converter without the MPS read, and of the postsolve. The postsolve program reads and presolves the MPS file again.
    The primary accounting takes read, presolve and hash off; second_presolve=True takes only the read off"""
    c = [x for x in PREP[lp]["convert"] if x["rc"] == 0]
    again = median(x["read_s"] + (0 if second_presolve else x["presolve_s"] + x["hash_s"]) for x in c)
    return median(x["wall_s"] - x["read_s"] for x in c), max(0.0, median(PREP[lp]["post_wall_s"]) - again)


def cell(lp, config, tol, second_presolve=False):
    """one record with its verdicts, `loop` and `total` seconds. None if there is no run"""
    r = RUNS[lp, config, tol]
    if r["state"] == "not_run":
        return None
    if r["state"] == "skipped":
        return dict(dict.fromkeys(RULES, False), loop=None, total=None, iters=None, run=False)
    claimed = r["status"] in ("CONVERGED", "OPTIMAL")
    if config in MW:
        before, after = prep_seconds(lp, second_presolve)
        loop = r["loop_s"]
        total = before + r["read_reduced_s"] + r["setup_s"] + loop + after if claimed else None
    else:
        loop, total = max(0.0, r["api_s"] - r["api_start_s"]), r["create_s"] + r["solve_wall_s"]
    return dict(verdicts(lp, tol, claimed, r), loop=loop, total=total, iters=r["iters"], run=True)


def barrier(lp):
    r = BARRIER[lp]
    claimed = r["status"] == "OPTIMAL"
    return dict(
        verdicts(lp, "1e-6", claimed, r),
        loop=None,
        iters=r["iters"],
        total=r["create_s"] + r["solve_wall_s"] if claimed else None,
        run=True,
    )


# ---- aggregates

split = lambda *s: [n for n in LP if LP[n]["split"] in s]
GROUPS = {
    "all 56": list(LP),
    "LPfeas 49": [n for n in LP if LP[n]["lpfeas"]],
    "seen 7": split("seen"),
    "held-out 49": split("initial_held_out", "prototype_contact", "clean_new"),
    "new 37": split("prototype_contact", "clean_new"),
    "new 36": [n for n in split("prototype_contact", "clean_new") if n != "cont1"],
    "clean held-out 39": split("initial_held_out", "clean_new"),
    "clean new 27": split("clean_new"),
}
gm = lambda v: math.exp(math.fsum(map(math.log, v)) / len(v)) if v else None
sgm10 = lambda v: math.exp(math.fsum(math.log(t + 10) for t in v) / len(v)) - 10


def compute():
    """name -> value for everything that the paper may quote"""
    V = {}
    C = {(n, c, t): cell(n, c, t) for n in LP for c in CONFIGS for t in TOLS}
    C.update({(n, "barrier", "1e-6"): barrier(n) for n in LP})
    slow = {(n, c, t): cell(n, c, t, True) for n in LP for c in CONFIGS for t in TOLS}

    def score(g, t, c, rule, C=C):
        q = [(n, C[n, c, t]) for n in GROUPS[g]]
        return sum(x[rule] for _, x in q), sgm10([x["total"] if x[rule] else LP[n]["cap_s"] for n, x in q])

    def duel(g, t, a, b, rule, C=C):
        w = [0, 0, 0]
        both = []
        for n in GROUPS[g]:
            x, y = (C[n, c, t]["total"] if C[n, c, t][rule] else INF for c in (a, b))
            w[2 if x == y == INF else 0 if x < y else 1] += 1
            if max(x, y) < INF:
                both.append(n)
        return "-".join(map(str, w)), both

    ratio = lambda names, t, a, b, z, C=C: gm([C[n, a, t][z] / C[n, b, t][z] for n in names])

    for g in GROUPS:
        for t in TOLS:
            for c in CONFIGS + (("barrier",) if t == "1e-6" else ()):
                if (c, t) == ("hpr_default", "1e-8"):
                    continue
                for rule in RULES:
                    V[f"solved|{g}|{t}|{c}|{rule}"], V[f"sgm10|{g}|{t}|{c}|{rule}"] = score(g, t, c, rule)
                for a in ("diag64", "mixed"):
                    if a == c:
                        continue
                    for rule in RULES:
                        V[f"win-loss-neither|{g}|{t}|{a}|{c}|{rule}"], both = duel(g, t, a, c, rule)
                        V[f"both|{g}|{t}|{a}|{c}|{rule}"] = len(both)
                        for z in ("total",) + (() if c == "barrier" else ("loop", "iters")):
                            if both:
                                V[f"ratio {z}|{g}|{t}|{c}/{a}|{rule}"] = ratio(both, t, c, a, z)
            four = [n for n in GROUPS[g] if all(C[n, c, t]["claimed"] for c in MW + ("cuopt_pdlp",))]
            V[f"four|{g}|{t}"] = len(four)
            for a, b in (
                ("cuopt_pdlp", "scalar64"),
                ("scalar64", "diag64"),
                ("diag64", "mixed"),
                ("cuopt_pdlp", "diag64"),
                ("cuopt_pdlp", "mixed"),
            ):
                for z in ("iters", "loop", "total"):
                    V[f"four {z}|{g}|{t}|{a}/{b}"] = ratio(four, t, a, b, z)

    # one LP and solver: seconds with the mark of the best rule that it passes
    for (n, c, t), x in C.items():
        if x is None:
            continue
        if not x["claimed"]:
            V[f"cell|{n}|{t}|{c}"] = "err" if c == "barrier" and BARRIER[n]["status"] == "NUMERICAL_ERROR" else "tl"
            continue
        V[f"cell|{n}|{t}|{c}"] = (f"{x['total']:.1f}" if x["total"] >= 100 else f"{x['total']:.2f}") + (
            "" if x["either"] else "p" if x["primal"] else "*"
        )
        V[f"seconds|{n}|{t}|{c}"], V[f"loop|{n}|{t}|{c}"], V[f"iters|{n}|{t}|{c}"] = x["total"], x["loop"], x["iters"]
        V[f"iteration ratio|{n}|{t}|{c}/diag64"] = (
            x["iters"] / C[n, "diag64", t]["iters"] if C[n, "diag64", t]["claimed"] else None
        )
    for (n, c, t), r in RUNS.items():
        if r.get("kkt"):
            V[f"kkt error|{n}|{t}|{c}"], V[f"objective|{n}|{t}|{c}"] = error(r["kkt"]), r["kkt"]["P"]
    for n, r in BARRIER.items():
        if r["kkt"]:
            V[f"kkt error|{n}|1e-6|barrier"], V[f"primal residual|{n}|1e-6|barrier"] = error(r["kkt"]), r["kkt"]["pr_rel"]

    # counts of runs, failures, precision
    done = [r for r in RUNS.values() if r["state"] == "run"]
    V["runs|mw"] = len({(r["lp"], r["config"]) for r in done if r["config"] in MW})
    V["runs|hpr_default"] = sum(r["config"] == "hpr_default" for r in done)
    V["runs|three baselines|1e-6"], V["runs|three baselines|1e-8"] = (
        sum(r["config"] in BASE[:3] and r["tol"] == t for r in done) for t in TOLS
    )
    V["runs|all"] = V["runs|mw"] + V["runs|hpr_default"] + V["runs|three baselines|1e-6"] + V["runs|three baselines|1e-8"]
    V["runs|barrier"] = len(BARRIER)
    V["telemetry|max temperature"] = max(r["gpu"]["temp_max"] for r in done if r["gpu"])
    V["telemetry|max vram gib"] = max(r.get("vram_gib") or 0 for r in done)
    clocks = sorted(r["gpu"]["clock_mean"] for r in done if r["gpu"])
    V["telemetry|median clock"] = clocks[len(clocks) // 2]
    mine = [(k, x) for k, x in C.items() if k[1] in MW and x["claimed"]]
    V["mw points|claimed"] = len(mine)
    V["mw points|fail strict"] = sum(not x["strict"] for _, x in mine)
    V["mw points|names that fail strict"] = " ".join(sorted({k[0] + "@" + k[2] for k, x in mine if not x["strict"]}))
    V["fp64 fallback|runs"] = sum(RUNS[n, "mixed", "1e-6"]["fp64_fallback_iter"] is not None for n in LP)
    for n in LP:
        V[f"fp64 fallback|{n}"] = RUNS[n, "mixed", "1e-6"]["fp64_fallback_iter"]
    both = [n for n in LP if C[n, "diag64", "1e-6"]["claimed"] and C[n, "mixed", "1e-6"]["claimed"]]
    V["same iterations|diag64 mixed|1e-6"], V["both|diag64 mixed|1e-6"] = (
        sum(C[n, "diag64", "1e-6"]["iters"] == C[n, "mixed", "1e-6"]["iters"] for n in both),
        len(both),
    )
    V["postsolve clips to 0"] = sum(prep_seconds(n, False)[1] == 0 for n in LP)
    pair = [n for n in LP if C[n, "diag64", "1e-6"]["claimed"] and C[n, "cuopt_pdlp", "1e-6"]["claimed"]]
    V["median ratio total|all 56|1e-6|cuopt_pdlp/diag64"] = median(
        C[n, "cuopt_pdlp", "1e-6"]["total"] / C[n, "diag64", "1e-6"]["total"] for n in pair
    )
    V["ms per iteration|all 56|1e-6|cuopt_pdlp/diag64"] = gm(
        [
            C[n, "cuopt_pdlp", "1e-6"]["loop"]
            / C[n, "cuopt_pdlp", "1e-6"]["iters"]
            / (C[n, "diag64", "1e-6"]["loop"] / C[n, "diag64", "1e-6"]["iters"])
            for n in pair
        ]
    )
    for g in ("LPfeas 49", "all 56"):
        wrong = [n for n in GROUPS[g] if C[n, "hpr_default", "1e-6"]["claimed"] and not C[n, "hpr_default", "1e-6"]["either"]]
        V[f"claims without either|{g}|hpr_default|1e-6"] = len(wrong)
        V[f"claims above 1e-3 in both conventions|{g}|hpr_default|1e-6"] = sum(
            min(error(RUNS[n, "hpr_default", "1e-6"][k]) for k in ("kkt", "kkt_reduced_cost")) > 1e-3 for n in wrong
        )
    for t in TOLS:
        for name, rivals in (("first-order", BASE), ("first-order and barrier", BASE + ("barrier",))):
            if t == "1e-8" and "barrier" in rivals:
                continue
            V[f"faster valid rival|{name}|{t}"] = sum(
                any(x and x["either"] and x["total"] < (C[n, "diag64", t]["total"] or INF) for x in (C[n, c, t] for c in rivals))
                for n in LP
            )
    faster = [
        n
        for n in GROUPS["LPfeas 49"]
        if C[n, "hpr_default", "1e-6"]["claimed"]
        and C[n, "hpr_default", "1e-6"]["total"] < (C[n, "diag64", "1e-6"]["total"] or INF)
    ]
    V["faster by claim|LPfeas 49|1e-6|hpr_default"] = len(faster)
    for n in LP:
        if C[n, "diag64", "1e-6"]["claimed"]:
            k = RUNS[n, "diag64", "1e-6"]["kkt"]
            V[f"objective error|{n}|1e-6|diag64"] = abs(k["P"] - LP[n]["ref_P"]) / (1 + 2 * abs(LP[n]["ref_P"]))
    V["strict but not primal|LPfeas 49|1e-6|diag64"] = " ".join(
        sorted(n for n in GROUPS["LPfeas 49"] if C[n, "diag64", "1e-6"]["strict"] and not C[n, "diag64", "1e-6"]["primal"])
    )
    src = [r["ref_source"] for r in LP.values()]
    V["reference|published log"] = sum("published log" in s for s in src)
    V["reference|mw"] = sum(".mw_" in s for s in src)
    V["reference|other solver"] = len(src) - V["reference|published log"] - V["reference|mw"]

    V["largest relative distance of ref_P from the exact interval"] = max(
        max(r["exact_interval"][0] - r["ref_P"], r["ref_P"] - r["exact_interval"][1], 0) / (1 + abs(r["ref_P"]))
        for r in LP.values()
        if r["exact_interval"]
    )

    # barrier
    lost = [n for n in LP if not C[n, "barrier", "1e-6"]["claimed"]]
    for s in ("OPTIMAL", "TIME_LIMIT", "NUMERICAL_ERROR", "PROCESS_TIMEOUT"):
        V[f"barrier status|{s}"] = sum(r["status"] == s for r in BARRIER.values())
    V["barrier not claimed, diag64 strict"] = sum(C[n, "diag64", "1e-6"]["strict"] for n in lost)
    V["barrier claimed, diag64 not"] = " ".join(
        sorted(n for n in LP if C[n, "barrier", "1e-6"]["claimed"] and not C[n, "diag64", "1e-6"]["claimed"])
    )
    V["barrier claims with a dual residual above 1e-3"] = " ".join(
        sorted(n for n in LP if C[n, "barrier", "1e-6"]["claimed"] and BARRIER[n]["kkt"]["du_rel"] > 1e-3)
    )
    V["barrier claims with a KKT error above 1e-3"] = " ".join(
        sorted(n for n in LP if C[n, "barrier", "1e-6"]["claimed"] and error(BARRIER[n]["kkt"]) > 1e-3)
    )

    # the second presolve charged in full
    V["second presolve|sgm10|LPfeas 49|1e-6|diag64"] = score("LPfeas 49", "1e-6", "diag64", "claimed", slow)[1]
    V["second presolve|ratio total|all 56|1e-6|cuopt_pdlp/diag64"] = ratio(pair, "1e-6", "cuopt_pdlp", "diag64", "total", slow)
    V["second presolve|seconds|288_22_8|1e-6|diag64"] = slow["288_22_8", "diag64", "1e-6"]["total"]
    V["second presolve|win-loss-neither|held-out 49|1e-6|diag64|cuopt_pdlp|claimed"] = duel(
        "held-out 49", "1e-6", "diag64", "cuopt_pdlp", "claimed", slow
    )[0]

    # the option sweep before the freeze. A run without the tolerance counts double its iterations
    table = {}
    for r in load("sweep.json")["rows"]:
        for t, k in (("1e-6", "iters_1e-6"), ("1e-8", "iters_1e-8")):
            if r["lp"] != "288_22_8":
                table.setdefault((r["options"], t), {}).setdefault(r["lp"], []).append(
                    r[k] if r[k] is not None else 2 * r["iters"]
                )
        V[f"sweep run|{r['lp']}|{r['options']}|check {r['check']}"] = " / ".join(
            f"{r[k]:,}" for k in ("iters_1e-6", "iters_1e-8") if r[k] is not None
        )
    mean = {}
    for (o, t), by in table.items():
        if t == "1e-6":
            V.update({f"sweep|{o}|{n}": float(f"{gm(v):.4g}") for n, v in by.items()})
        mean[o, t] = gm([gm(v) for v in by.values()])
        V[f"sweep|{o}|mean|{t}"] = float(f"{mean[o, t]:.4g}")
    grid = [f"beta {b}, kappa {k}" for b in ("0.5", "0.75", "1") for k in (100, 1000, 10000)]
    for t in TOLS:
        V[f"sweep range|nine beta x kappa settings|{t}"] = (
            f"{min(mean[o, t] for o in grid):,.0f} to {max(mean[o, t] for o in grid):,.0f}"
        )

    # published iteration counts of older versions
    for old, c in (("cupdlpx_0.3.0", "cupdlpx"), ("hpr_0.1.4", "hpr_default")):
        q = {
            n: C[n, c, "1e-6"]["iters"] / r["published_iters"][old][0]
            for n, r in LP.items()
            if r["published_iters"].get(old) and r["published_iters"][old][1] == "OPTIMAL" and C[n, c, "1e-6"]["claimed"]
        }
        V[f"published|{c}|shared"], V[f"published|{c}|equal"] = len(q), sum(x == 1 for x in q.values())
        V[f"published|{c}|within 5%"], V[f"published|{c}|above 1.5x"] = (
            sum(abs(x - 1) <= 0.05 for x in q.values()),
            sum(max(x, 1 / x) > 1.5 for x in q.values()),
        )
    return V


# ---- comparison


def same(value, printed):
    """the value rounds to the printed text. The printed text sets the number of digits"""
    if value is None:
        return False
    if isinstance(value, str):
        return value == printed
    s = printed.replace(",", "")
    if "e" in s:
        return (
            f"{value:.{len(s.split('e')[0].split('.')[1]) if '.' in s else 0}e}"
            == f"{float(s):.{len(s.split('e')[0].split('.')[1]) if '.' in s else 0}e}"
        )
    return f"{value:.{len(s.split('.')[1]) if '.' in s else 0}f}" == s


def structure():
    """the tables are complete and the pins agree with each other"""
    need = lambda ok, what: bad.append(what) if not ok else None
    bad = []
    pins = load("pins.json")
    sizes = {
        "all 56": 56,
        "LPfeas 49": 49,
        "seen 7": 7,
        "held-out 49": 49,
        "new 37": 37,
        "new 36": 36,
        "clean held-out 39": 39,
        "clean new 27": 27,
    }
    for g, k in sizes.items():
        need(len(GROUPS[g]) == k, f"size of {g}")
    need(len(set(GROUPS["held-out 49"]) & set(GROUPS["LPfeas 49"])) == 44, "overlap of held-out 49 and LPfeas 49")
    need(set(RUNS) == {(n, c, t) for n in LP for c in CONFIGS for t in TOLS}, "runs.json has 56 x 7 x 2 records")
    need(set(BARRIER) == set(LP) == set(PREP), "barrier.json and prep.json have the 56 LPs")
    for n, r in LP.items():
        need(r["cap_s"] == (600 if r["nnz"] >= 5e6 else 300), f"time limit of {n}")
        need(len(r["mps_sha256"]) == 64, f"SHA-256 of {n}")
    for (n, c, t), r in RUNS.items():
        if r["state"] == "not_run":
            need((c, t) == ("hpr_default", "1e-8"), f"no run of {c} on {n}")
        elif r["state"] == "skipped":
            need(t == "1e-8" and RUNS[n, c, "1e-6"]["status"] not in ("OPTIMAL", "CONVERGED"), f"skipped run of {c} on {n}")
        elif c in MW:
            need((r["loop_s"] is not None) == (r["status"] == "CONVERGED"), f"loop time of {c} on {n}")
    need(pins["solver_sha256_in_every_mw_run"] == pins["frozen_files"]["mw_pdhg.py"], "the runs used the frozen solver")
    need(
        all(r["rc"] in (0, 1) for r in RUNS.values() if r["state"] == "run"),
        "every A100 run ended by itself. 137 would be a kill for lack of memory",
    )
    t = load("lean_theory.json")
    need(
        set(t["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
        and not any(t["lean_exit"].values())
        and not any(t["leanchecker_exit"].values())
        and t["nanoda_exit"] == 0,
        "Lean record",
    )
    need(
        sum(t["theorems_with_axiom_check"].values()) == len(set(t["theorems"])) == 189
        and t["con_leche_declarations"] == 5506
        and t["lines"]["MetricPDHG.lean"] == 4208,
        "counts of the Lean record",
    )
    for n, r in pins["frozen_files"].items():
        need(len(r) == 64, f"SHA-256 of {n}")
    return bad


def main():
    verbose = "-v" in sys.argv[1:]
    V = compute()
    expected = load("expected.json")
    failed = 0
    bad = structure()
    print(f"structure   {'ok' if not bad else 'FAIL ' + '; '.join(bad)}")
    failed += len(bad)
    for part in expected["parts"]:
        wrong = 0
        for name, printed in part["claims"].items():
            value = V.get(name)
            ok = same(value, printed)
            wrong += not ok
            if verbose or not ok:
                print(f"  {'ok  ' if ok else 'FAIL'} {name}: paper {printed}, data {value}")
        failed += wrong
        print(f"{len(part['claims']) - wrong:4d} of {len(part['claims']):4d} match   {part['where']}")
    print("\nHeadline, A100 80GB, total seconds, pure FP64 diag64 against cuOpt PDLP on the LPs that both claim")
    for g in ("all 56", "held-out 49", "clean new 27"):
        for t in TOLS:
            k = f"{g}|{t}|cuopt_pdlp/diag64|claimed"
            print(
                f"  {g:13s} {t}: {V[f'both|{g}|{t}|diag64|cuopt_pdlp|claimed']:2d} LPs, total {V['ratio total|' + k]:.2f}x, loop {V['ratio loop|' + k]:.2f}x, iterations {V['ratio iters|' + k]:.2f}x"
            )
    print("\nLPfeas 49 at 1e-6: solved and SGM10 seconds by rule\n  " + f"{'':12s}" + "".join(f"{r:>16s}" for r in RULES))
    for c in CONFIGS + ("barrier",):
        print(
            f"  {c:12s}"
            + "".join(f"{V[f'solved|LPfeas 49|1e-6|{c}|{r}']:>8d}, {V[f'sgm10|LPfeas 49|1e-6|{c}|{r}']:6.2f}" for r in RULES)
        )
    print(f"\n{'ALL MATCH' if not failed else f'{failed} MISMATCHES'}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
