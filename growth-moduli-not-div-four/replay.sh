#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname -- "$here")"
case "${1:-}:$#" in
  :0) linear=0 ;;
  --linear:1) linear=1 ;;
  *) echo "Usage: $0 [--linear]" >&2; exit 2 ;;
esac
base="$root/growth"
mod6="$root/growth-mod6-balanced"
lean="$(command -v "${LEAN_BIN:-lean}")"
[[ "$("$lean" --version)" == *'version 4.19.0'*6caaee842e94* ]]
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir "$out/base" "$out/six" "$out/odd" "$out/double"
(cd "$mod6" && sha256sum -c BalancedSixSources.sha256)
(cd "$here/odd" && sha256sum -c CandidateSources.sha256)
(cd "$here/double" && sha256sum -c DoubleSources.sha256)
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
  check "$here/odd" "$out/odd" "$mod"
done
export LEAN_PATH="$out/double:$LEAN_PATH"
for mod in OddDoubleCore OddDoubleEndpoints OddDoubleFinal; do
  check "$here/double" "$out/double" "$mod"
done
if [[ "$linear" == 1 ]]; then
  (cd "$here/linear"; sha256sum -c DoubleLinearSources.sha256)
  mkdir "$out/linear"
  export LEAN_PATH="$out/linear:$LEAN_PATH"
  for mod in LinearSubset LinearSwitch OddDoubleLinearCore OddDoubleLinearFinal; do
    check "$here/linear" "$out/linear" "$mod"
  done
fi
echo 'PASS: moduli not divisible by 4'
