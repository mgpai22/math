# Large-scale linear programming

Two research drafts by Shishir Pai. Neither has been peer reviewed.

- [MW-PDHG](results/mw-pdhg/README.md) · [paper](results/mw-pdhg/paper/paper.pdf) · [scope](results/mw-pdhg/REVIEW.md). A GPU solver adapts coordinate weights at restarts. The convergence proof concerns exact arithmetic. The 56-model comparison measures the implementation.
- [excert](results/excert-lean/README.md) · [paper](results/excert-lean/paper/paper.pdf) · [scope](results/excert-lean/REVIEW.md). Exact arithmetic separates a good numerical answer from a feasible one. Two rows in the 16-million-row TIMES model contradict one another as written. A different certificate bounds the objective for a widened problem.

## Check the distribution

Run from this directory on Linux. The evidence check needs Python 3.11+ and GNU coreutils, but no GPU, network, or solver.

```sh
python3 -B verify.py evidence
python3 -B verify.py lean
python3 -B verify.py papers
```

`verify.py all` runs those checks in order. The first verifies SHA-256, catalog links and arithmetic on archived observations. The second needs the official Lean 4.36.0 distribution (no Mathlib). It checks the theory, negative controls, proof libraries and two-row infeasibility proof. The last uses pdfLaTeX with Latin Modern, microtype, xurl and the standard LaTeX packages, then compares text with Poppler's pdftotext. Each paper also builds independently: in its `paper/` directory, run `pdflatex -jobname=paper main.tex` three times. The bibliography is included as TeX.

The checks do not rerun the A100 campaign, generate large certificates or verify the multi-gigabyte proof archive. The individual result directories describe those boundaries and the inputs for further checks.

The author used Google Gemini Neon, OpenAI Astra 6.3 and Anthropic Claude Opus 5.6 for software, proofs, experiments, drafting and internal review. They are not authors.
