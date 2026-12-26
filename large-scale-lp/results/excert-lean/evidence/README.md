# Evidence for the exact-certificate paper

This directory holds the exact bounds of 18 feasible LPs, the interval and the infeasibility proof of `288_22_8`, and the recorded Lean checks for all of them. `check.py` recomputes the gaps in exact fractions, cross-checks the records, and compares both with 819 numbers printed in the paper.

```
python3 check.py        # -v prints every comparison
```

It needs Python 3.8 or later and no packages, takes under a second, and exits with 1 on any mismatch.

The paper has not been peer reviewed.

## What the check shows

It **proves** two things from the files here:

- the arithmetic from the exact bounds `P`, `D0`, `eps` and `norm1` to each gap;
- the contradiction between two rows of `288_22_8`. `farkas.json` has both rows with the text of the MPS file.

It **compares** everything else. The verdicts of the GMP programs, of the binding check and of the Lean checkers are recorded results. The LPs, the vectors and the Lean files are not here, only their SHA-256.

## Files

| File in `data/` | Content |
|---|---|
| `certificates.json` | 22 exact certificates: `P`, `D0`, `norm1`, `eps`, GMP verdicts, SHA-256 of the MPS file and the vectors |
| `lean_monolithic.json` | 17 models with the whole LP in one Lean file: checkers, binding, statement check |
| `lean_sharded.json` | `fome13`, `dlr1` and `288_22_8` as many modules: the same, with SHA-256 and times of each module |
| `farkas.json` | the two contradicting rows of `288_22_8` and their recorded checks |
| `parse_agreement.json` | both final GMP programs read all 19 MPS files and wrote equal dumps |
| `clean_machine.json` | repeat on a fresh Ubuntu machine from public downloads |
| `end_to_end.json` | SoPlex 8.1.0 exact, HiGHS + excert and MW-PDHG + excert on 19 LPs |
| `pins.json` | SHA-256 of verifiers, binding tools and Lean libraries |
| `expected.json` | the numbers printed in the paper, by table or section |

## Distinctions that matter

- **Exact and widened.** The 18 feasible LPs have `eps = 0`. 13 of them have `P = D`, which is the exact optimum. The interval of `288_22_8` holds for rows widened by 2.69e-11. At `eps = 0`, and for every `eps` below 5e-14, `288_22_8` has no feasible plan.
- **Full model and endpoints.** A full-model theorem contains every entry of the LP. An endpoints theorem takes the bounds as hypotheses and proves only the gap. The certificates `288_22_8_gpu`, `_mixed` and `_sharp` have endpoints theorems only.
- **Monolithic and sharded.** 17 models are one file. `dlr1` and `288_22_8` exist only as modules, 136 and 653 of them. `fome13` has both forms. Sharded seconds are wall time over 8 to 22 parallel processes. Do not compare them with `lean -j1`.
- **Lean and binding.** Lean accepts a true theorem about any LP. The binding check compares each number of the Lean files with the MPS text.

Recorded Lean checkers:

| Model | lean | leanchecker | nanoda | con-leche |
|---|---|---|---|---|
| 14 monolithic models | pass | pass | pass | pass |
| `netlarge1`, `netlarge6` | pass | pass | exit 134 | pass |
| `cont1_l` | pass | pass | exit 134 | exit 3, no verdict |
| `dlr1`, sharded | pass | pass | pass | not run |
| `288_22_8`, sharded | pass | pass | not run | not run |
| `288_22_8`, two rows | pass | pass | pass | pass |

nanoda needed 804.5 s for sharded `dlr1` and reported 131,599 declarations with no typechecker errors. An earlier run ended with exit 0 but logged no verdict, so it does not count.

Three details of these records:

- For `s82` the exact gap is 2.93e-10 ppm. The Lean theorem states the rounded ceiling 1e-9 ppm for the same `P` and `D`.
- On 12 of the 17 monolithic models all four checkers ran in one session. For `savsched1`, `woodlands09`, `stormG2_1000`, `L1_sixm250obs` and `rail2586`, `lean` ran before, and the others used its compiled file.
- The module `ExcertCore` of the sharded proofs is an extract of `ExcertCore.lean` with lemmas of `LPCore.lean`. `pins.json` has the SHA-256 of both.

## Provenance

- The bounds come from the JSON output of the GMP programs. The Lean results come from the logs of the checkers.
- `check.py` recomputes each `modules_sha256` from the module list, and the CPU and memory totals from the module records.
- The two rows in `farkas.json` were cut from the MPS file with SHA-256 `01145eb2...`, which is Zenodo record 18953379.

## Not included or not confirmed

- **Final GMP programs on all certificates.** The recorded verdicts come from earlier executables (`f8315f3e`, `b008fe32`). For the final sources (`bfd7c46c`, `91182ce7`) there is a record that both parse all 19 files alike. No log shows that they checked all archived certificates again.
- **Final binding tool on the monolithic files.** 16 of 17 files have a recorded pass with version `30fe5382`. The record of `cont1_l` does not name the version. No log shows a pass with the final version `1e98658f`.
- **Statement check of `netlarge6`.** It ran before the check of the inductive types existed, so its digest is missing.
- **Binding of `dlr1` on the local machine.** The pass is recorded, the time is not. The run on the node took 328.7 s and 9.0 GiB.
- **con-leche on sharded `dlr1`** did not run. Any time for it is a projection.
- **nanoda exit 134.** The stack overflow is in the log of `netlarge1`. For `cont1_l` and `netlarge6` only the exit code is known.
- **Clean machine.** The first statement check failed on the four full models, because that version could not read long lists. The corrected version passed. The first of the two clean machines is not included.
- **Public test sets.** The results on 145 Netlib, Kennington and HiGHS LPs, on 1,000 random LPs, and the counts of fuzz and attack tests are not here.
- **Vectors, Lean files and kernel exports.** They are too large. The Lean text of `288_22_8` alone has 4.8 GB.
