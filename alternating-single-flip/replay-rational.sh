#!/usr/bin/env bash
# Rebuild only the twenty full source modules, sequentially, with no project oleans.
set -euo pipefail
src="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_bin="${LEAN_BIN:-$(command -v lean || true)}"
[[ -n "$lean_bin" ]] || { echo "set LEAN_BIN to official Lean 4.19.0";exit 2; }
[[ "$lean_bin" = /* ]] || lean_bin="$(command -v "$lean_bin")"
[[ "$("$lean_bin" --version)" == *'version 4.19.0,'* ]] || { echo 'requires Lean 4.19.0';exit 2; }
tmp="$(mktemp -d)"
cd "$tmp"
printf 'Clean build directory: %s\n' "$tmp"
cp "$src"/upstream-lite/{Growth,Digits}.lean "$src"/{AltComplement,AltDefectCore,AltWord,AltEnd,AltColumns,AltMatrix,AltCharTwo,AltCharTwoKernel,AltCharTwoCount,AltCharTwoJordan,AltIntegralAlgebra,AltIntegralLiteral,AltIntegralNormal,AltIntegralKernelStep,AltBallot,AltIntegralRationalRank,AltIntegralRankCertificate,AltRationalCoordinates}.lean .
"$lean_bin" --version
export LEAN_PATH="$tmp"
for mod in Growth Digits AltComplement AltDefectCore AltWord AltEnd AltColumns AltMatrix AltCharTwo AltCharTwoKernel AltCharTwoCount AltCharTwoJordan AltIntegralAlgebra AltIntegralLiteral AltIntegralNormal AltIntegralKernelStep AltBallot AltIntegralRationalRank AltIntegralRankCertificate AltRationalCoordinates; do
  printf '\n[build] %s\n' "$mod"
  "$lean_bin" -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
printf "\nComplete. Compiled source copies and fresh oleans are in %s\n" "$tmp"
