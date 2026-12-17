#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 ]] || { echo "usage: $0 GROWTH_OBJ MOD6_OBJ" >&2; exit 2; }
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
growth="$(realpath "$1")"
mod6="$(realpath "$2")"
lean --version | grep -F 'version 4.19.0'
export LEAN_PATH="$out:$mod6:$growth"
for mod in OddSwitchConstants OddSwitchArithmetic OddSwitchWords OddUlamAssembly OddUlamCertificate OddUlamFinal; do
  echo "Compile $mod"
  lean --tstack=65536 --root="$here" -DwarningAsError=true -o "$out/$mod.olean" "$here/$mod.lean"
done
