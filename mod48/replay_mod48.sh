#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin="${LEAN_BIN:-lean}"
"$lean_bin" --version
out="$(mktemp -d)"
export LEAN_PATH="$out"
check() {
  local src="$1" name
  name="$(basename -- "$src" .lean)"
  printf 'CHECK %s\n' "$src"
  "$lean_bin" -j1 -DwarningAsError=true -o "$out/$name.olean" "$src"
}
check ModularRecursion.lean
check ModularWordArithmetic.lean
check LoopOccupancy.lean
for src in mod48lean/*.lean; do check "$src"; done
printf 'CHECK Mod48Surjectivity.lean\n'
"$lean_bin" -j1 -DwarningAsError=true Mod48Surjectivity.lean
printf 'PASS: complete modulo-48 endpoint\n'

