#!/usr/bin/env bash
set -euo pipefail
[[ $# == 4 ]] || { echo "usage: $0 GROWTH_OBJ MOD6_OBJ ODD_OBJ DOUBLE_OBJ" >&2; exit 2; }
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="${OUT_DIR:-$(mktemp -d)}"
mkdir -p "$out"
growth="$(realpath "$1")"
mod6="$(realpath "$2")"
odd="$(realpath "$3")"
double="$(realpath "$4")"
lean --version | grep -F 'version 4.19.0'
export LEAN_PATH="$out:$double:$odd:$mod6:$growth"
compile() {
  local m="$1"
  echo "Compiling $m"
  lean --tstack=65536 --root="$here" -DwarningAsError=true -DmaxHeartbeats=0 -o "$out/$m.olean" "$here/$m.lean"
}
for m in OddComplement OddHexChoose OddHexCore OddHexEndpoints HexTailTableData; do compile "$m"; done
for i in $(seq 0 45); do compile "HexTailChunk$i"; done
for m in HexTailTable PreparedTrie HexTrieData HexTrieSelect; do compile "$m"; done
for i in $(seq 0 34); do compile "HexTrieBlock$i"; done
for m in HexTrieProof HexTrieLeaves0 HexTrieLeaves1 HexTrieLeaves2 HexTrieLeaves3 HexTailCert OddHexFinal; do compile "$m"; done
echo 'PASS: all 97 modules of the Hex trie closure'
