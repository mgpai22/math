# Scope of the MW-PDHG result

This is an unrefereed draft. Internal AI-assisted checks are not independent scientific peer review.

## What Lean proves

In [MetricPDHG.lean](lean/MetricPDHG.lean), `LP.adaptive_halpern_pdhg_global` and `LP.adaptive_halpern_pdhg_restart_rules` bound squared distance to the solution set in exact arithmetic. They assume an optimal pair and a bound on the cumulative product of weight changes. After warmup every epoch must be sufficiently long or meet the specified residual test. The error-bound constant exists but need not be small. The comparison optimum can change with the epoch.

These are not proofs that the GPU program implements the recurrence exactly, that the restart heuristic always satisfies the hypotheses, or that GPU arithmetic has a given error. The mixed-precision iteration cap can stop an epoch early.

## What the timings mean

The 2.52× number is the geometric mean of cuOpt PDLP total time divided by FP64 MW-PDHG total time on the 50 common solver claims out of 56 at 10⁻⁶. It is not a speedup on 56 verified solutions. The separate original-model “either KKT” check passed 51 MW-PDHG and 44 cuOpt PDLP results. Failure counts and shifted means include unsuccessful runs. Seven models informed tuning; 27 had no development contact. The comparison uses single trials on one A100 and excludes the MPS read.

The [evidence checker](evidence/README.md) recomputes aggregates from saved run records. It does not rerun the solvers or validate raw GPU vectors. The [companion paper](../excert-lean/paper/paper.pdf) explains how a tolerance-based check can pass on a model with no exact feasible point.
