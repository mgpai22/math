# excert: exact certificates for linear programs

[Paper](paper/paper.pdf) · [TeX](paper/main.tex) · [Two-row proof](lean/TimesInfeasible.lean) · [Evidence](evidence/README.md) · [Scope](REVIEW.md)

Start with `python3 -B evidence/check.py`. This checks exact fractions and the two sparse rows without downloading a benchmark. Run `lean -j1 lean/TimesInfeasible.lean` with Lean 4.36.0 to prove the contradiction in the embedded rows. Comparing them with the original input is a separate operation.

## Generate a certificate

Use Linux on x86-64 with g++ 17 or a compiler supporting C++17, make, GMP with C++ bindings, zlib and bzip2 headers, gzip, bzip2, zstd, Python 3.11+, NumPy, SciPy and highspy. Set MODEL to the path of a feasible MPS file and OUT to an unused output directory. Use a small instance first.

```sh
make -C excert/src
bash excert/verify/build.sh
./excert/excert certify "$MODEL" --out "$OUT" --lean full
python3 excert/verify/verify_lean_binding.py "$MODEL" "$OUT/Certificate.lean"
```

For non-system GMP, pass `GMP=/path/to/prefix` to make and set `GMP_PREFIX` for the build script. A full proof must pass both Lean and the MPS comparison. See [the verifier specification](excert/verify/SPEC.md) for the accepted MPS dialects, sign conventions and witness format. The optional nanoda configuration in this directory is for the single-file commands in Appendix B.

## Check archived inputs

[ASSETS.sha256](ASSETS.sha256) identifies two separate, optional local archives. Neither archive, the original LP files nor compiled Lean caches are in Git. The witness tar contains compressed vectors for 22 claims and the Farkas ray. The proof tar contains only the 653 Lean modules of the widened model. From this directory, with ASSETS set to an absolute directory containing both archives:

```sh
(cd "$ASSETS" && sha256sum -c SHA256SUMS)
tar -xf "$ASSETS/exact-witnesses.tar"
tar --zstd -xf "$ASSETS/288_22_8-lean-sharded.tar.zst"
```

For example, obtain [woodlands09.mps.bz2](https://plato.asu.edu/ftp/lptestset/woodlands09.mps.bz2) and set MODEL to its path. The example has exact objective zero. The verifiers load tail and delta files by stem. Verify the input hash and all companion file hashes against [certificates.json](evidence/data/certificates.json) before attributing a verdict to the archived claim.

```sh
w=exact-witnesses/woodlands09
excert/verify/bin/verify_primal_mps "$MODEL" "$w/x.f64.zst" --eps 0 --expect P=0
excert/verify/bin/verify_dual_mps "$MODEL" "$w/y.f64.zst" --eps 0 --expect D0=0
```

The full sharded example uses the original [TIMES benchmark](https://doi.org/10.5281/zenodo.18953379). Set MODEL to the matching 288_22_8.mps.gz and LEAN_BIN to the absolute directory of the Lean 4.36.0 binaries. Allow 4.8 GB just for the extracted source, additional space for compiled modules, and over 40 GiB of RAM for binding. Use more than four workers only with sufficient memory. The runner requires an explicit binary directory in this distribution, unlike the archived runner identified in the evidence.

```sh
s=cert_suite/lean_leap/sharded
python3 "$s/verify_shards.py" "$MODEL" 288_22_8-lean
python3 "$s/check_shards.py" 288_22_8-lean --lean-bin "$LEAN_BIN" --steps lean,leanchecker --jobs 4
```

The first command compares numerical data and module templates. The second checks the proofs. These stages answer different questions.
