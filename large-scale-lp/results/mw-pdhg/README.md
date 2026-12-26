# MW-PDHG

[Paper](paper/paper.pdf) · [TeX](paper/main.tex) · [Lean](lean/MetricPDHG.lean) · [Checks and data](evidence/README.md) · [Review scope](REVIEW.md)

MW-PDHG chooses one step size per row and column. Each restart uses the displacement of the last epoch to update the weights. The weighted sums of absolute coefficients determine a stable pair of diagonal step matrices.

## Check without a GPU

```sh
python3 -B evidence/check.py
bash lean/verify.sh
```

Use the official Lean 4.36.0 binaries on PATH. The script builds in a fresh directory, checks axiom output and runs negative controls. For additional replays it looks for leanchecker, leanexport, nanoda_bin and con-leche next to the Lean binary. If using elan, run `LEAN="$(elan which lean)" bash lean/verify.sh`.

## Solve one LP

On Linux install a C/C++17 compiler with OpenMP, make, OpenSSL, zlib and bzip2 headers. Use Python with NumPy, SciPy, highspy and CuPy for your CUDA version. Set MODEL to the absolute path of an MPS file (plain, gzip or bzip2). Use a fresh output directory.

```sh
cd mw_pdhg
make -j4
./mps_to_gpu convert "$MODEL" input.mwg --part off --presolve safe --threads 1
python3 mw_pdhg.py input.mwg out --mode diag --prec fp64 --tol 1e-6 --time 300
./mps_to_gpu post "$MODEL" input.mwg out
python3 kkt_check.py "$MODEL" out --tol 1e-6
```

The scalar comparison changes `--mode diag` to `--mode scalar`. The timing protocol for larger models is in Section 6. This directory includes the frozen source files, not a prebuilt native binary. The binary line in `FROZEN_SHA256SUMS` identifies the historical build, not what your compiler must produce. The unmodified PSLP source from [dance858/PSLP](https://github.com/dance858/PSLP) at f33b3200 is under its [Apache 2.0 license](mw_pdhg/third_party/PSLP/LICENSE).
