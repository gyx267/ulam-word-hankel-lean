#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname -- "$here")"
base="$root/growth"
mod6="$root/growth-mod6-balanced"
lean="$(command -v "${LEAN_BIN:-lean}")"
[[ "$("$lean" --version)" == *'version 4.19.0'*6caaee842e94* ]]
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir "$out/base" "$out/six" "$out/fixed"
(cd "$mod6" && sha256sum -c BalancedSixSources.sha256)
(cd "$here" && sha256sum -c SHA256SUMS)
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
export LEAN_PATH="$out/fixed:$LEAN_PATH"
for mod in FixedQSwitch FixedQCertificates FixedQCore FixedQFinal; do
  check "$here" "$out/fixed" "$mod"
done
echo 'PASS: fixed moduli 5, 7, and 9'
