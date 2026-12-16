#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean="${LEAN_BIN:-lean}"
"$lean" --version
for f in Growth Digits Hankel SingleOne Endpoint; do
  o="$tmp/$f.olean"
  "$lean" -DwarningAsError=true -o "$o" "$f.lean"
done
