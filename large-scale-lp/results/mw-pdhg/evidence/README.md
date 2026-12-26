# Evidence for the MW-PDHG paper

This directory holds the recorded result of every run behind the benchmark numbers of the paper: 548 first-order runs and 56 barrier runs on one NVIDIA A100 80GB, over 56 public LPs. `check.py` derives the verdicts, total times and aggregates again and compares them with 1,431 numbers printed in the paper.

```
python3 check.py        # -v prints every comparison
```

It needs Python 3.8 or later and no packages, takes under a second, and exits with 1 on any mismatch. It does not solve an LP.

The paper has not been peer reviewed.

## Files

| File in `data/` | Content |
|---|---|
| `lps.json` | 56 LPs: size, SHA-256 of the MPS file, time limit, split, reference optimum, iteration counts from the published logs |
| `runs.json` | 56 LPs x 7 configurations x 2 tolerances: status, iterations, seconds by part, residuals on the original LP, GPU clock and temperature |
| `prep.json` | seconds of the MW-PDHG converter and postsolve, for each repetition |
| `barrier.json` | 56 runs of cuOpt 26.10.1 barrier without crossover, at 1e-6 |
| `sweep.json` | option sweep on seen LPs before the freeze, 17 settings on five LPs with `--check` 80, 100 and 125, and 7 runs on `288_22_8` |
| `pins.json` | SHA-256 of the six frozen solver files, versions, options, hardware |
| `lean_theory.json` | recorded check of the Lean convergence proof: source SHA-256, exit codes, names of the 189 theorems |
| `expected.json` | the numbers printed in the paper, by table or section |

`diag64`, `mixed` and `scalar64` are MW-PDHG with the diagonal metric in FP64, the diagonal metric in mixed precision, and a scalar weight in FP64.

## Verdicts

A run can pass four rules. `check.py` applies them to the recorded residuals. Every rule needs the claim of the solver.

- **claimed**: the solver reports an optimal point.
- **strict**: the largest of primal residual, dual residual and gap is at most the tolerance. The reduced costs are `c - A'y`.
- **either**: strict, or the same test with the reduced costs that the solver returned.
- **primal**: the primal residual is at most the tolerance `t`, and the objective is within `t (1 + 2|P*|)` of the reference optimum `P*`.

cuPDLPx stops on a dual slack that it does not export. Judge it by the claimed and primal rules.

An unsolved run counts with its time limit in the shifted geometric mean: 300 s below 5 million nonzeros, 600 s from there on.

Total time leaves out the read of the MPS file. The MW-PDHG postsolve reads and presolves the file a second time, and the main numbers subtract this. `check.py` also computes the result with the second presolve charged.

## Splits

| Split | LPs | Contact before the benchmark |
|---|--:|---|
| `seen` | 7 | used to choose the options |
| `initial_held_out` | 12 | none on the GPU, except one early run of `cont11` |
| `prototype_contact` | 10 | 8 in a CPU prototype, 2 in a test of the graph partitioner |
| `clean_new` | 27 | none |

"Held-out 49" is every LP that is not `seen`. "Clean held-out 39" also leaves out `prototype_contact`. "LPfeas 49" is the public Mittelmann set. It overlaps held-out 49 in 44 LPs.

## Provenance

- The records come from the result files that the benchmark runner wrote, one for each run. The derived verdicts and times were compared with the original collection script: no difference in 784 records.
- The SHA-256 of `mw_pdhg.py` in `pins.json` is in the output of all 168 MW-PDHG runs.
- The reference optimum is an MW-PDHG point on 40 LPs, a point of another solver on 12, and a published log on 4. So the primal rule is not independent on the 40. For 19 LPs, exact bounds exist in the companion data set. Every reference optimum lies in those bounds or within 7e-9 of them, relative.

## Not included or not confirmed

- **HPR-LP-C version.** The build is a public commit of 0.1.3 with later changes. The published logs used 0.1.4, which was not public. Which of the two is newer is not known.
- **Solution vectors.** The residuals are the recorded output of the KKT checker. To compute them again, repeat the runs.
- **Solver logs and GPU traces.** `runs.json` keeps the clock and the highest temperature.
- **Noise.** Each configuration ran once on the GPU. Only the converter and the postsolve ran three times, on LPs below 5 million nonzeros. Differences on LPs under 2 s say little.
- **Snapshot time.** MW-PDHG subtracts the time to write snapshots from its loop time itself. The data cannot confirm this.
- **Earlier laptop sweep** on an RTX 3080 Ti and its exact audit of 72 points. This data set has neither.
- **Structure numbers** for `288_22_8`, such as the weight bounds by region, and the operator norms of the prototype.
- **Times of others** on H200, B200 and Spark GPUs. Only the iteration counts of the published LPfeas logs are here.
- **`dlr2` with barrier** has no residuals. The process stopped at the outer time limit.
