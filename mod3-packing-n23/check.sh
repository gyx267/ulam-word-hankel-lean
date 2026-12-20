#!/bin/sh
# Run from the unpacked directory with Linux, g++, Python 3 and coreutils.
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d)
printf 'Fresh output directory %s\n' "$work"
python3 audit.py "$work/decoded.txt" > "$work/audit.log"
cmp audit.log "$work/audit.log"
cat "$work/audit.log"
g++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o "$work/verify"
"$work/verify" "$work/decoded.txt" obstruction.txt > "$work/verification.log"
cmp verification.log "$work/verification.log"
cat "$work/verification.log"
g++ -std=c++17 -O3 -Wall -Wextra -pedantic reproduce.cpp -o "$work/reproduce"
(
    cd "$work"
    ./reproduce > reproduction.log
    ./verify matching.txt obstruction.txt baseline.txt counts.txt > combined.log
)
cmp "$work/decoded.txt" "$work/matching.txt"
for name in obstruction.txt counts.txt reproduction.log; do
    cmp "$name" "$work/$name"
done
# Check that the shown one-for-two swap really works against the baseline.
python3 - "$work" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
old = (273, 274, 275)
new = {(258, 259, 275), (273, 131857, 785)}
used = set()
found = False
for line in (p/'baseline.txt').read_text().splitlines():
    triple = tuple(map(int, line.split()))
    if triple == old:
        found = True
    else:
        used.update(triple)
if not found or not all(used.isdisjoint(t) for t in new):
    raise ValueError('example conflicts with baseline')
for line in (p/'matching.txt').read_text().splitlines():
    new.discard(tuple(map(int, line.split())))
if new:
    raise ValueError('example triples not found')
print('PASS one-for-two example')
PY
# Negative tests. Require the expected failure reason, not just a nonzero exit.
head -1 "$work/decoded.txt" > "$work/bad.txt"
head -1 "$work/decoded.txt" >> "$work/bad.txt"
if "$work/verify" "$work/bad.txt" obstruction.txt > "$work/bad.log" 2>&1; then
    echo 'duplicate word accepted' >&2
    exit 1
fi
grep -q 'word used at least twice' "$work/bad.log"
head -1 obstruction.txt > "$work/bad-roots.txt"
head -1 obstruction.txt >> "$work/bad-roots.txt"
if "$work/verify" "$work/decoded.txt" "$work/bad-roots.txt" > "$work/bad-roots.log" 2>&1; then
    echo 'duplicate root accepted' >&2
    exit 1
fi
grep -q 'invalid or repeated obstruction root' "$work/bad-roots.log"
echo 'PASS fresh reconstruction, byte comparisons and negative tests'
