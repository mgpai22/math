#!/bin/bash
# Compiles every module with warnings as errors, checks the axioms, and runs the negative controls.
# The other kernels that ship with Lean 4.36.0 (leanchecker, nanoda, con-leche) check the result again when
# they are next to the lean binary. Builds in a temporary directory.
set -euo pipefail
cd "$(dirname "$0")"
LEAN=$(command -v "${LEAN:-lean}")
MODULES="LPCore MetricPDHG InteriorDualLift GeneralFarkas CertTemplate TestAll TestAdaptive"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
export LEAN_PATH="$work/build"
cp ./*.lean "$work/"
cd "$work"
mkdir build
"$LEAN" --version
sha256sum "$LEAN" $(printf '%s.lean ' $MODULES)

for m in $MODULES; do
  echo "== lean -j1 -DwarningAsError=true $m.lean"
  "$LEAN" -j1 -DwarningAsError=true -o "build/$m.olean" "$m.lean" | tee "build/$m.out"
  echo "exit 0"
done

echo "== checks"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' $(printf '%s.lean ' $MODULES); then exit 1; fi
echo "source: no sorry, admit, native_decide, axiom or unsafe"
if grep -hE '^import' $(printf '%s.lean ' $MODULES) | grep -vxE "import (Init|${MODULES// /|})"; then exit 1; fi
echo "imports: Init and the modules above only"
for t in TestAll TestAdaptive; do
  asked=$(grep -c '^#print axioms' "$t.lean")
  good=$(tr '\n' ' ' < "build/$t.out" | sed "s/ '/\n'/g" |
    grep -cE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, *(propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms")
  echo "axioms: $good of $asked theorems use only propext, Classical.choice, Quot.sound ($t)"
  [ "$asked" = "$good" ]
done

# Each control changes one number in the tests. Lean must reject each one.
control() {
  local test=${3:-TestAll}.lean
  sed "$2" "$test" > "build/$1.lean"
  if cmp -s "$test" "build/$1.lean"; then echo "control $1: no change made"; exit 1; fi
  if "$LEAN" -j1 -DwarningAsError=true "build/$1.lean" > "build/$1.out"; then
    echo "control $1: accepted, FAIL"; exit 1
  fi
  echo "control $1: rejected, $(grep -m1 -o 'error.*' "build/$1.out")"
}
echo "== negative controls"
control wrong_tstar 's| = 1/16 ∧| = 1/17 ∧|'
control wrong_ppm 's|ynear (1/1000) 1 (10^6) = false|ynear (1/1000) 1 (10^6) = true|'
control long_step 's|fun i => eta \* s i / Rw i|fun i => 101/100 * eta * s i / Rw i|'
control wrong_farkas 's|1 ≤ eps := by|11/10 ≤ eps := by|'
control wrong_plan 's|par.Feasible (1/3)|par.Feasible (33/100)|'
control wrong_distortion 's|(9/8) = 5/4 ∧|(9/8) = 6/5 ∧|' TestAdaptive
control wrong_variation 's|(fun s => r s \* r s) t ≤ 4 := by|(fun s => r s * r s) t ≤ 3 := by|' TestAdaptive

BIN=$(cd "$(dirname "$(command -v "$LEAN")")" && pwd)
export PATH="$BIN:$PATH"
if [ -x "$BIN/leanchecker" ] && [ -x "$BIN/leanexport" ] && [ -x "$BIN/nanoda_bin" ] && [ -x "$BIN/con-leche" ]; then
  echo "== other kernels"
  # one module per process: with six or more modules in one process this leanchecker sometimes segfaults
  for m in $MODULES; do "$BIN/leanchecker" "$m"; echo "leanchecker $m: exit 0"; done
  names=$(cat build/TestAll.out build/TestAdaptive.out | sed -nE "s/^'([^']+)' (depends on|does not depend).*/\1/p" | sort -u)
  "$BIN/leanexport" TestAdaptive -- $names > build/export.ndjson
  echo '{"export_file_path":"build/export.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_declars":[],"print_success_message":true,"num_threads":4}' > build/nanoda.json
  echo "leanexport: $(wc -w <<< "$names") theorems, $(stat -c %s build/export.ndjson) bytes"
  "$BIN/nanoda_bin" build/nanoda.json |& tee build/nanoda.log
  grep -q 'with no typechecker errors' build/nanoda.log
  "$BIN/con-leche" --verified --jobs=4 build/export.ndjson
  rm -f build/export.ndjson
else
  echo "== other kernels: not installed next to $LEAN, skipped"
fi
echo "ALL CHECKS PASSED"
