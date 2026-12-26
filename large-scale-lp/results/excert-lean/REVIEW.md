# Scope of the excert result

This is an unrefereed draft. The [evidence ledger](evidence/README.md) distinguishes kernel checks, external comparisons and arithmetic on archived measurements.

## Three claims about TIMES

1. The two entries in [farkas.json](evidence/data/farkas.json) are complete sparse rows. The same sum of 288 variables has to be at most 78.2181833845297 and at least 78.2181833845298. [Cert.infeasible](lean/TimesInfeasible.lean) rules out every rational plan at any uniform row widening below 5 × 10⁻¹⁴. These two rows suffice; the Lean file does not contain the remaining rows.
2. A separate primal witness attains that widening on the full model. The two-row proof alone establishes necessity, not sufficiency. The archived sharp witness was checked by exact arithmetic; its Lean endpoint calculation takes the bounds as inputs.
3. At a larger widening of about 2.69 × 10⁻¹¹, an interval certificate covers 93,254,832 entries and bounds the relative objective gap by 0.000760 ppm. Lean and leanchecker replayed the 653 modules with the same kernel implementation. Neither nanoda nor con-leche ran on this proof.

## What remains external

The kernel proves statements about the model encoded in Lean, not about bytes on a server. File identity, MPS semantics, comparison with the packed model and the implementation of the checkers remain external. The corresponding evidence includes failed and omitted runs. The 18 feasible models used no widening; 13 have matching exact endpoints. Successful independent checker runs reached 30 million entries in con-leche and 18,365,107 in nanoda on different models.

Some measurements precede the final verifier changes. In particular the GMP times in Appendix A come from the archived two-read programs. The [companion paper](../mw-pdhg/paper/paper.pdf) describes one way to produce approximate starting points.
