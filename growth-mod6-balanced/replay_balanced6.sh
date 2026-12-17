#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
old="$(cd "${1:?pass the growth directory from public commit da96e7edfd99cea3d51200440294e48b0acd8f2d}" && pwd)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v "$lean")"
[[ "$("$lean" --version)" == *'version 4.19.0'*6caaee842e94* ]]
out="$(mktemp -d)"; trap 'rm -rf "$out"' EXIT
(cd "$src"; sha256sum -c BalancedSixSources.sha256)
mkdir "$out/growth" "$out/new"
cp "$old"/*.lean "$old"/replay.sh "$out/growth/"
(cd "$out/growth"; LEAN="$lean" bash replay.sh)
export LEAN_PATH="$out/new:$out/growth"
check() { "$lean" --root="$src" -DwarningAsError=true -o "$out/new/$1.olean" "$src/$1.lean"; }
check UlamMod3Lift
check UlamMod6Lift
check BalancedSixTableData
for k in {0..16}; do check "BalancedSixChunk$k"; done
check BalancedSixTable
check BalancedSixCore
check BalancedSixResult
check BalancedSixFinal
