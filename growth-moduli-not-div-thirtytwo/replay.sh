#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname -- "$here")"
base="$root/growth"
mod6="$root/growth-mod6-balanced"
quad="$root/growth-moduli-not-div-four"
lean="$(command -v "${LEAN_BIN:-lean}")"
[[ "$("$lean" --version)" == *'version 4.19.0'*6caaee842e94* ]]
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir "$out/base" "$out/six" "$out/odd" "$out/double"
(cd "$mod6" && sha256sum -c BalancedSixSources.sha256)
(cd "$quad/odd" && sha256sum -c CandidateSources.sha256)
(cd "$quad/double" && sha256sum -c DoubleSources.sha256)
cp "$base"/*.lean "$base/replay.sh" "$out/base/"
(cd "$out/base" && LEAN_PATH= LEAN="$lean" bash replay.sh)
check() {
  local src="$1" dest="$2" mod="$3"
  echo "Building $mod"
  "$lean" --tstack=65536 --root="$src" -DwarningAsError=true -o "$dest/$mod.olean" "$src/$mod.lean"
}
export LEAN_PATH="$out/six:$out/base"
for mod in UlamMod3Lift UlamMod6Lift BalancedSixTableData "BalancedSixChunk"{0..16} BalancedSixTable BalancedSixCore BalancedSixResult BalancedSixFinal; do
  check "$mod6" "$out/six" "$mod"
done
export LEAN_PATH="$out/odd:$LEAN_PATH"
for mod in OddSwitchConstants OddSwitchArithmetic OddSwitchWords OddUlamAssembly OddUlamCertificate OddUlamFinal; do
  check "$quad/odd" "$out/odd" "$mod"
done
export LEAN_PATH="$out/double:$LEAN_PATH"
for mod in OddDoubleCore OddDoubleEndpoints OddDoubleFinal; do
  check "$quad/double" "$out/double" "$mod"
done

(cd "$here/trie"; sha256sum -c SHA256SUMS)
(cd "$here/linear"; sha256sum -c SHA256SUMS)
mkdir "$out/hex" "$out/linear"
export PATH="$(dirname -- "$lean"):$PATH"
OUT_DIR="$out/hex" bash "$here/trie/replay-hex-trie.sh" "$out/base" "$out/six" "$out/odd" "$out/double"
OUT_DIR="$out/linear" bash "$here/linear/replay-hex-linear.sh" "$out/base" "$out/six" "$out/odd" "$out/double" "$out/hex"
