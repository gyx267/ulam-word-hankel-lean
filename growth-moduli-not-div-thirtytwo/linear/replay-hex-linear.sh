#!/usr/bin/env bash
set -euo pipefail
[[ $# == 5 ]] || { echo "usage: $0 GROWTH_OBJ MOD6_OBJ ODD_OBJ DOUBLE_OBJ HEX_OBJ" >&2; exit 2; }
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="${OUT_DIR:-$(mktemp -d)}"
mkdir -p "$out"
growth="$(realpath "$1")"
mod6="$(realpath "$2")"
odd="$(realpath "$3")"
double="$(realpath "$4")"
hex="$(realpath "$5")"
lean --version | grep -F 'version 4.19.0'
export LEAN_PATH="$out:$hex:$double:$odd:$mod6:$growth"
for m in LinearSubset LinearSwitch OddHexLinearCore OddHexLinearEndpoints OddHexLinearFinal; do
  echo "Compiling $m"
  lean --tstack=65536 --root="$here" -DwarningAsError=true -o "$out/$m.olean" "$here/$m.lean"
done
echo 'PASS: all five new modules'
