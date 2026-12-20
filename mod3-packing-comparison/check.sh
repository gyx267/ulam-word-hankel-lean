#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o "$work/verify"
for n in 20 21 22 23; do
    if [ "$n" = 23 ]; then
        folder=../mod3-packing-n23
    else
        folder="$n"
    fi
    base64 -d "$folder/matching.b64" > "$work/ranks.bin"
    "$work/verify" "$n" "$folder/obstruction.txt" "$work/ranks.bin"
done
