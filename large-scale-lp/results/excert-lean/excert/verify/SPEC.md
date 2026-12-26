# What the two verifiers accept, and what they claim

`verify_primal_mps.cpp` and `verify_dual_mps.cpp` are two programs for one text. Each has its own reader, number parser, name table, dialect code and sums. Each has its own SHA-256: the primal program holds the constant table of FIPS 180-4, the dual program computes the constants from the first 64 primes with integer roots. They share the C++ standard library, GMP, and the external programs `gzip`, `bzip2` and `zstd`. Neither includes a file of the lifter.

## 1. Claims

The file defines the LP `minimise offset + c'x`, `lo <= A x <= hi`, `l <= x <= u`. For `OBJSENSE MAX` both programs negate `c` and the offset. Every number in the JSON is in this minimisation form. Fields that end in `_in_file_sense` have the sign of the file.

`F(eps)` holds the points that meet every column bound exactly and every finite row side after it moves outward by `eps`.

| Status | Program and mode | What was checked in exact arithmetic |
|---|---|---|
| `PRIMAL_FEASIBLE` | primal | `x` is in `F(eps)`, so `OPT(eps) <= P` |
| `UNBOUNDED` | primal `--unbounded RAY` | the same, and `d` is in the recession cone with `c'd < 0` |
| `DUAL_INFEASIBLE` | primal `--ray-only RAY` | the ray only |
| `LOWER_BOUND` | dual | no sign failure, so every point of `F(eps)` costs at least `D_eps = D_0 - eps norm1(y)` |
| `INFEASIBLE` | dual `--farkas` | no sign failure and `row_lower > col_upper`, so `F(eps)` is empty for every `eps < eps_min` |
| `INFEASIBLE_BOUNDS` | dual `--empty-box` | one column has `l > u` |
| `PARSED` | either, `--parse-only` | the file is an LP under the stated dialect |
| `FAILED` | either | a check or a claim failed. Exit 1 |
| `REJECTED` | either | the input is not accepted. Exit 2 |

`r = c - A'y`. `y_i > 0` pays `lo_i` and `y_i < 0` pays `hi_i`. `r_j > 0` pays `l_j` and `r_j < 0` pays `u_j`. If that side is infinite, the entry is a sign failure and the bound is minus infinity. The dual program never prints a partial sum in that case.

`eps_min = (row_lower - col_upper) / norm1(y)` with `row_lower = sum y_i side_i` and `col_upper = max of y'A x over the column box`.

`--expect KEY=VALUE` compares a value of the run with a claim, exactly. A witness can be changed and still be a valid witness for another value. Only a claim finds such a change. Keys: `sha256` (model file), `files` (SHA-256 of all witness files, joined by commas, in the order of the JSON), `fingerprint`, `dims`, and per program `P`, `L1`, `worst`, `slope`, `ray_L1`, `ray_worst`, or `D0`, `D_eps`, `norm1`, `row_part`, `column_part`, `eps_min`, `row_lower`, `col_upper`.

**One pass.** Each input file (model, witness, delta, dictionary) is opened once and read once. A thread adds the raw bytes to the SHA-256 and passes the same bytes to the decompressor or to the parser. The digest therefore belongs to the bytes that were checked, also if another process changes the file during the run. A pipe can stand in for every input file.

## 2. Witness files

- `NAME.f64`: little-endian binary64, one per column (plan, ray) or row (prices), in file order. The length must be exact. Infinities and NaN are rejected.
- `NAME.tail.f64`: a second value per entry. The entry is the exact sum of the two.
- `NAME.delta`: lines `<index> <num>/<den>` or `<index> <integer>`. Each line replaces an entry. Any order, no index twice.
- If neither `--tail` nor `--delta` is given, files of these names next to `NAME.f64` are used. The JSON lists every file with its SHA-256.
- `--prices-dict` (dual): `P <k> <num>/<den>` with `k = 0, 1, 2, ...`, and `R <row> <k>`. Rows that are not named have price 0.
- Text files (model, delta, dictionary) may be compressed with gzip, bzip2 or zstd. The magic bytes decide. For `.f64` data the suffix `.gz`, `.bz2` or `.zst` of the name decides, because a binary64 value can start with any bytes.

## 3. The MPS text

**Lines.** `\n` or `\r\n`. Blank lines and lines with `*` in column 1 are skipped. A section line starts in column 1, a data line starts with a blank or a tab. Section names, row types and the words after `OBJSENSE` may be in lower case. Bound types must be in upper case. Text after `ENDATA` is not read, and the JSON reports it. A damaged or truncated compressed file is rejected.

**Free format** (default). Fields are separated by blanks and tabs. A name is any other string of bytes without control characters.

**Fixed format** (`format=fixed`). Columns 2-3, 5-12, 15-22, 25-36, 40-47, 50-61 are the fields 1 to 6. Every other column must be blank. Names may hold blanks.

**Control characters.** A byte below 32 is no part of a name or a number. A free-format data line that holds one is rejected, except for tabs, also when it stands in an inline comment. The same holds for a section line other than `NAME`. A fixed-format data line may not even hold a tab. Lines with `*` in column 1, the `NAME` line and the text after `ENDATA` are not looked at. Bytes from 127 on are ordinary characters.

**Inline comments** in free format. A word that starts with `$` in field 3 or 5 starts a comment, also after a complete record. A word that starts with `*` does so only after a complete record.

**Inline comments** in fixed format, in every section except `ROWS`. A `$` in column 15 or in column 40, the first column of field 3 or field 5, starts a comment that reaches to the end of the line. A `$` in any other column does not, and neither does `*`.

**A comment that could be a name.** The line is rejected if the start of its comment is a declared name. The start is the first word in free format, and the eight columns of the field without blanks at the end in fixed format. In `COLUMNS` the declared names are the row names. In `RHS`, `RANGES` and `BOUNDS` they are the row names and the column names. So a reader without inline comments cannot find an entry that this one drops.

**Numbers.** `[+-] digits [. digits] [(e|E|d|D) [+-] digits]`, at least one digit before the exponent. The value is an integer times `10^k` with `abs(k) <= 100000`, where the integer holds all digits of the text, so `k` is the written exponent minus the number of digits behind the point. The written exponent has at most 9 digits after its leading zeros. A longer one is rejected, also if a long fraction would bring `k` back into the range. No conversion to binary64 takes place.

**Sections.** `NAME`, `OBJSENSE` (value on the same line or the next, before `COLUMNS`), `OBJNAME` (before `ROWS`), `ROWS`, `COLUMNS`, then `RHS`, `RANGES`, `BOUNDS` in any order, each at most once and each optional, then `ENDATA`. Every other section is rejected.

**Objective.** The N row of `OBJNAME`, else the first N row. Without an N row the cost is 0. RHS value `v` on the objective means offset `-v`. RANGES on an N row must be 0.

**Columns.** One block per column. `'MARKER'` lines with `'INTORG'` and `'INTEND'` mark integer columns. Other markers are rejected. In fixed format `'MARKER'` stands in field 3 and the kind in field 5. The fields 1, 4 and 6 of such a line are not read, and field 2 is a free name. Integrality is ignored. The JSON then says `relaxation: true`.

**Row sides.** `b` is the RHS value or 0, `R` the RANGES value.

| Type | no range | `R > 0` | `R < 0` | `R = 0` |
|---|---|---|---|---|
| `L` | `(-inf, b]` | `[b - R, b]` | `[b - abs(R), b]` | `[b, b]` |
| `G` | `[b, inf)` | `[b, b + R]` | `[b, b + abs(R)]` | `[b, b]` |
| `E` | `[b, b]` | `[b, b + R]` | `[b - abs(R), b]` | `[b, b]` |

**Bounds.** `LO UP FX FR MI PL BV LI UI`. `MI` leaves the upper side. `PL` leaves the lower side. `BV` is `[0, 1]`. A column without a record has `[0, inf)`. Two records for the same side of one column are rejected. `FR MI PL BV` may carry a number, which is ignored.

## 4. Dialect keys

| Key | Default | Other values | Case |
|---|---|---|---|
| `format` | `free` | `fixed` | see section 3 |
| `negup` | `reject` | `zero`, `minf` | upper bound below 0 and no record for the lower side: lower side stays 0, or becomes infinite |
| `dup` | `reject` | `first`, `sum` | the same row twice in one column |
| `sets` | `reject` | `first` | a second RHS, RANGES or BOUNDS set |
| `nrows` | `drop` | `reject` | N rows that are not the objective |
| `intdef` | `reject` | `one`, `inf` | upper side of an integer column without a bound record |
| `inf` | `1e20` | `never` | a side or bound of magnitude `>= 1e20`, or the text `inf` / `infinity`, is infinite. With `never` magnitudes are finite and the text is rejected |

An infinite RHS is accepted only where it removes the side (`L` with `+inf`, `G` with `-inf`) and only without a range. An infinite range removes the side that it would open. A lower bound of `+inf` and an upper bound of `-inf` are rejected.

## 5. Canonical dump

`--dump F` writes the parsed model. Both programs write the same bytes for the same model and dialect.

```
excert-model 1
dialect format=free negup=reject ...
subset <k>                 only with --dump-rows
c <col> <cost>             nonzero costs, minimisation form
a <col> <row> <value>      nonzero entries, by column, then by row
r <row> <lo> <hi>          -inf and inf for infinite sides
b <col> <l> <u>
o <offset>
s min|max                  sense of the file
i <integer columns>
n <rows> <cols> <nonzeros>
end
```

Indices start at 0. A number is an integer without trailing zeros, followed by `e<k>` unless `k = 0`. The cost of a column stands before its entries. `--dump-rows FILE` (one index per line) keeps only these rows, the columns that they touch, and all numbers of the `n` line.

## 6. Fingerprint

`sum over records of s(s(s(tag) ^ i) ^ j) * value mod p`, with `p = 2^61 - 1` and `s` the splitmix64 step (add `0x9e3779b97f4a7c15`, then the two multiply-xorshift rounds). `i` is the row or 0, `j` the column or 0. Tags: 1 entry, 2 cost, 3 / 4 lower / upper row side, 5 / 6 lower / upper column side, 7 offset. An infinite side has the tag plus 16 and the value 1. Costs and offset are in minimisation form. It finds differences in interpretation. It is not a security hash: two models with one fingerprint can be built. The SHA-256 of the file is in the JSON.

## 7. Binding of a Lean certificate

The header of a full certificate of `../py/excert_lean.py` holds two lines:

```
model_sha256 <SHA-256 of the raw bytes of the MPS file>
canonical_dump_sha256 <SHA-256 of the dump of section 5>
```

An infeasibility certificate holds the rows of its ray only. Its second line is the digest of the dump with `--dump-rows` for these rows, and the line says so. `verify_lean_binding.py MODEL FILE.lean` reads the MPS text by a parser of its own, decodes every number of the Lean file, compares them exactly, and recomputes both digests. It needs no other file of this project. The header proves nothing by itself: the comparison of the numbers does.

**The text of the Lean file.** The program reads the raw bytes from the first `/-` to the last line against the text that the emitter writes. Names, order, spaces, comments, statements and proofs must be equal byte by byte. The proof library must have one of three known SHA-256. Only numbers are free, and each has one spelling: ASCII digits without a leading zero, `0x` with small letters, fractions in lowest terms. Numbers that follow from others must have the value that follows: the names of the chunks, the first column of a group, `N` and `k`, a number that occurs twice. Denominators of the LP are powers of 10, and a chunk has no bits behind its last field. Nothing is skipped, and no text is allowed at the end.

This matters because Lean resolves names. A definition `lp.Feasible` in the file changes the meaning of the final statement and not its text.

**What it prints.** The SHA-256 of the Lean file, the dialect, and `eps`, `P`, `D`, `k`, `epsMin` or the slope of the theorem. The author of the file chose the dialect, so the caller has to agree: every key that differs from its default in section 4 needs `--dialect KEY=VALUE`, else the file is not bound (exit 1). The reader refuses every text that sections 3 and 4 refuse for that dialect. The name of the model file and the 61-bit fingerprint in the comments are not checked.

**The kernel export.** `statement_check.py EXPORT.ndjson FILE.lean` checks that the final theorem in the export of `leanexport` is the known statement about the numbers of `FILE.lean`. It never opens the MPS file. Only the pair of both programs on one Lean file, with the same `lean_sha256` in both reports, ties the theorem to the MPS file.
