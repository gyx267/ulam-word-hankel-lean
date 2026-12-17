#!/usr/bin/env bash
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: $0 GROWTH_OBJ MOD6_OBJ MOD3_OBJ" >&2; exit 2; }
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
growth="$(realpath "$1")"
mod6="$(realpath "$2")"
mod3="$(realpath "$3")"
lean --version | grep -F 'version 4.19.0'
export LEAN_PATH="$out:$mod6:$mod3:$growth"
cd "$here"
for mod in FixedQSwitch FixedQCertificates FixedQCore FixedQFinal; do
  echo "Compile $mod"
  lean --tstack=65536 --root="$here" -DwarningAsError=true -o "$out/$mod.olean" "$here/$mod.lean"
done
