#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
L="${LEAN:-lean}"
"$L" --version
compile() { printf 'Building %s\n' "$1"; "$L" -DwarningAsError=true -o "$1.olean" "$1.lean"; }
compile Growth
compile UlamTruthPacked
compile FastNumeric
compile NumericChunkBase
for i in $(seq 0 41); do compile NumericChunk"$i"; done
compile NumericTable
compile PadWitnessPacked
compile UlamWeightedSCCFast
compile EdgeChunkBase
for i in $(seq 0 9); do compile EdgeChunk"$i"; done
compile EdgeTable
compile WeightedWalkPath
compile UlamPadding
compile GluePacked
compile LiteralCount
compile VerifiedData
compile Final
