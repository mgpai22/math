#!/bin/bash
# Builds both verifiers into bin/. The two programs share no source file.
set -euo pipefail
cd "$(dirname "$0")"
G=${GMP_PREFIX:-/usr}
mkdir -p bin
for p in verify_primal_mps verify_dual_mps; do
  g++ -O3 -std=c++17 -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread -I"$G/include" "$p.cpp" -o "bin/$p" \
    -L"$G/lib" -Wl,-rpath,"$G/lib" -lgmpxx -lgmp
done
sha256sum *.cpp bin/verify_primal_mps bin/verify_dual_mps
