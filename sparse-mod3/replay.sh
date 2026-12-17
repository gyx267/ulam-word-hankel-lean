#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
lean="$(command -v "${LEAN:-lean}")"
test "$("$lean" --short-version)" = "4.19.0"
test "$("$lean" --githash)" = "6caaee842e9495688c1567e78c0e68dbb96942aa"
"$lean" --version
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
cp "$here"/*.lean "$tmp"/
cd -- "$tmp"
export LEAN_PATH="$tmp"
if grep -nE '\b(sorry|admit|sorryAx|unsafe|native_decide)\b|^[[:space:]]*axiom\b' *.lean; then
  exit 1
fi
for f in Growth Digits Hankel SingleOne SparseDigitAbstract SparseDigitDyadic SparseDigitEndpoints LiteralTwoOne LiteralEnumeration RawHalving RawPartition RawAggregate SameCutCarry RawNeighbor EvenBaseline ExceptionalDiagonals OddGapPairs LiteralOddCount LiteralEvenExtras OneZeroCounts CompletedLiteralBridge CenterResidues ComplementResidues SparseResidueCounts SparseBias OrdinaryResidues; do
  echo "Rebuilding $f"
  "$lean" -DwarningAsError=true -o "$f.olean" "$f.lean"
done
echo 'PASS: literal sparse mod-3 counts and finite bounds; clean replay, 26 modules'

