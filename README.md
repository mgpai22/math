# Mathematical research notes

Research drafts by Shishir Pai on linear programming and discrete geometry. Each result has a paper, Lean 4 sources, Python checks and a `REVIEW.md` describing what the formal proof covers. None has been peer reviewed. The papers credit the AI tools used in their development.

The research index is at [shishirpai.com/math](https://shishirpai.com/math). [CITATION.cff](CITATION.cff) and DOI [10.5281/zenodo.25248163](https://doi.org/10.5281/zenodo.25248163) refer to the odd-polygon paper only.

## Projects

| Project | Main result | Lean coverage |
| --- | --- | --- |
| [large-scale-lp](large-scale-lp/README.md) | Adaptive step sizes for GPU linear programming and exact certificates for large models | Convergence under stated restart conditions; certificate proofs, including a two-row infeasibility proof |
| [odd-polygon-hulls](odd-polygon-hulls/README.md) | Sharp asymptotic hull area for odd-sided regular polygons | The main asymptotic theorem |
| [groemer-disks](groemer-disks/README.md) | Minimum convex hulls of unit disks: every minimizer is a Groemer packing (above one million disks, given Dickson's 1927 theorem) | All-size lower bound and rigidity for arbitrary finite sets of centres at distance at least 2, attainment through one million centers |
| [math-sprint](math-sprint/README.md) | Fourteen drafts on polycube volume spectra, polyiamonds, lattice hexagons, disk perimeters and connected segments, plus five disk supplements | Partial, per result |

## Where to start

1. [Latest disk proof](groemer-disks/results/groemer-disks/paper/paper.pdf) and [its verification instructions](groemer-disks/README.md). This is the most recent Lean project for the unit-disk question. It supersedes the sprint's formal coverage for the main disk result. Lean proves its all-size lower bound and rigidity for arbitrary finite sets of real centres at distance at least 2, and attainment through one million centers. The identification of that objective with hull area is the classical Steiner formula, outside Lean. At ordinary sizes the lower bound and its equality case are Wegner's 1986 theorem; the new content is the exceptional sizes and a uniform verified proof. The paper explains the external facts used for the general case.
2. [Sprint report](math-sprint/FINAL.md) and [research log](math-sprint/PROGRESS.md). These describe the original ten-hour effort, including failed approaches and open questions. The report predates the later disk verification. The sprint's disk folder also contains supplements that the newer proof does not cover.
3. [Odd-polygon project](odd-polygon-hulls/README.md). Its Lean project proves the main theorem, and an independent kernel checker accepted it.

## Sprint papers

- [Three small gaps in the volume spectrum of polycubes](math-sprint/results/polycube-volumes/paper/paper.pdf)
- [Filling the upper volume spectrum of polycubes](math-sprint/results/upper-spectrum/paper/paper.pdf)
- [A prime obstruction in the convex hull spectrum of polycubes](math-sprint/results/missing-119/paper/paper.pdf)
- [Every polycube excess from twenty to the maximum](math-sprint/results/from-twenty/paper/paper.pdf)
- [The small convex hull spectrum of polycubes](math-sprint/results/small-spectrum/paper/paper.pdf)
- [Connected systems of d+2 segments](math-sprint/results/gori-two/paper/paper.pdf)
- [Maximizing the convex hull of six connected segments](math-sprint/results/gori-six/paper/paper.pdf)
- [The convex hull of seven equal segments in three and four dimensions](math-sprint/results/gori-seven/paper/paper.pdf)
- [Counting polycubes of maximum convex hull volume](math-sprint/results/perfect-polycubes/paper/paper.pdf)
- [Classifying polyiamonds of maximum convex hull area](math-sprint/results/polyiamond-claim/paper/paper.pdf)
- [Two bounds for leaves of polyiamonds](math-sprint/results/polyiamond-leaves/paper/paper.pdf)
- [A direct correspondence between lattice hexagons and binary quadratic forms](math-sprint/results/hexagon-forms/paper/paper.pdf)
- [Minimum hulls of equal disks via angular defect](math-sprint/results/groemer-disks/paper/paper.pdf)
- [Shortest hulls of six through ten equal disks](math-sprint/results/disk-perimeters/paper/paper.pdf)

## Review status

In December 2026 six AI review passes examined the three geometry projects. They identified citation gaps, scope issues and a wrong constant in a lemma of the sprint disk paper. The argument holds with the corrected value. See the separate review notes for [MW-PDHG](large-scale-lp/results/mw-pdhg/REVIEW.md) and [excert](large-scale-lp/results/excert-lean/REVIEW.md).

## Verify

Each project pins Lean v4.36.0. The three geometry projects use the same Mathlib revision. The linear programming project uses Lean's standard distribution without Mathlib. Run the command for the project you want to check from this directory.

```sh
(cd large-scale-lp && python3 -B verify.py all)
(cd odd-polygon-hulls && python3 verify.py all)
(cd math-sprint && python3 -B verify.py all)
(cd groemer-disks && python3 -B verify.py all)
```

Use [elan](https://github.com/leanprover/elan) to select the toolchain. Allow several gigabytes of disk and about 16 GB of memory for Mathlib. The paper checks need pdfLaTeX and Poppler. See each project's README for its verification scope.

## License

[MIT](LICENSE). The adapted Lean code in `odd-polygon-hulls` keeps its own [MIT notice](odd-polygon-hulls/results/odd-polygon-hulls/lean/OddHulls/LICENSE-Gaur). The vendored PSLP source in `large-scale-lp` retains its [Apache 2.0 license](large-scale-lp/results/mw-pdhg/mw_pdhg/third_party/PSLP/LICENSE).
