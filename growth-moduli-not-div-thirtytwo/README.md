# Balanced exponential subfamilies at all positive moduli not divisible by 32

AI-generated mathematical proof and Lean 4.19.0 formalization. For every
positive integer m not divisible by 32, write q for the odd part of m. There is
an L ≤ 187 + 140(q−1) such that, for every n ≥ L, the binary Ulam words of
length n contain m disjoint lists of distinct words, one per numerical residue
modulo m, all of equal size at least 1.142^(n−L). The sufficient threshold is
not claimed optimal. This theorem says nothing about the relative frequencies
of the entire language, nor does it cover moduli divisible by 32.

The [linear endpoint](linear/OddHexLinearFinal.lean) uses a certified registry
of 128 terminal words and geometric switching slots. The [base endpoint](trie/OddHexFinal.lean)
has a quadratic sufficient threshold. For even m the power-of-two and odd
congruences hold on the **same word**; separate marginal counts are not combined.

Run `bash growth-moduli-not-div-thirtytwo/replay.sh` from the root with the
official Lean 4.19.0 toolchain (or set `LEAN_BIN`). The sequential replay first
builds the pinned growth, mod-6, odd and parity dependencies. Then it builds 97
base modules (46 truth-table shards, trie and four tail classes) and five linear
modules. No Mathlib dependency. Source manifests preserve the audited files
byte for byte; only author logs are omitted, in favor of independent replay
records. The Python files generate finite data and are not part of the trust
boundary.

## Independent verification

In fresh object directories, an independent reviewer rebuilt every one of the
[97 trie modules](trie/independent-replay.log) and all
[five linear modules](linear/independent-replay.log) using official Lean 4.19.0.
The final theorems' axiom lists are exactly `propext`, `Classical.choice`, and
`Quot.sound`. The run also checked all 5,836 truth rows, 419 trie edges,
and 128 exact accepting leaves. Log SHA-256:
- Trie: `8150b58dca432eb5ef593d3f744a79a47fd8ea9b5aab874b9ddb28e6c2b54452`
- Linear: `48769b8a0ab7e43f0e1fd5f07f10d2caa547f5b6e6eedfe3ae33da4c3a05c406`
