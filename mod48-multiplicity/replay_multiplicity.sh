#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
src="$PWD"
lean_bin="${LEAN_BIN:-lean}"
"$lean_bin" --version
sha256sum -c MultiplicitySources.sha256
work="$(mktemp -d)"
mkdir "$work/base" "$work/olean"
unzip -q ulam-mod48-lean-source.zip -d "$work/base"
cd "$work/base"
sha256sum -c Mod48Sources.sha256
cp -- "$src/Mod48Multiplicity.lean" .
export LEAN_PATH="$work/olean"
check() {
  local file="$1" name
  name="$(basename -- "$file" .lean)"
  printf 'CHECK %s\n' "$file"
  "$lean_bin" -j1 -DwarningAsError=true -o "$work/olean/$name.olean" "$file"
}
check ModularRecursion.lean
check ModularWordArithmetic.lean
check LoopOccupancy.lean
for file in mod48lean/*.lean; do check "$file"; done
check Mod48Surjectivity.lean
check Mod48Multiplicity.lean
printf 'PASS: complete mod-48 multiplicity theorem (44-bit and 96-bit bounds)\n'

