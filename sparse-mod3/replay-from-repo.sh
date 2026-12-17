#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cp "$here"/../two-one-counts/*.lean "$out/"
cp "$here"/*.lean "$here"/{README.md,proof-note.md,replay.sh,replay.log,SHA256SUMS} "$out/"
(cd "$out"; sha256sum -c SHA256SUMS)
if [[ ${1:-} == --sharp && $# == 1 ]]; then
  (cd "$here/sharp"; sha256sum -c SHA256SUMS)
  cp "$here/sharp/"*.lean "$out/"
  python3 - "$out/replay.sh" <<'PYCODE'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
old = 'OrdinaryResidues; do'
assert s.count(old) == 1
p.write_text(s.replace(old, 'OrdinaryResidues SparseSharp SparseSharpQuant; do')
              .replace('clean replay, 26 modules', 'clean replay, 28 modules'))
PYCODE
elif [[ $# != 0 ]]; then
  echo "Usage: $0 [--sharp]" >&2; exit 2
fi
(cd "$out"; bash replay.sh)
