# Exact counts of binary Ulam words with two ones

This AI-generated formalization counts the length-n binary Ulam words
with **exactly two ones**, including any leading zeros, for every n.
It is a sparse-layer count, not a result about the density or residue
distribution of the entire Ulam language.

[CompletedLiteralBridge.lean](CompletedLiteralBridge.lean) proves that the
corrected digit recurrence counts precisely the intended literal words
without duplicates, and gives exact closed forms for a dyadic cumulative
count and for lengths 2^(k+1) and 2^(k+1)−2. The [detailed verification README](README.md)
states all three formulas. It is retained exactly as it appeared in the
original verification bundle. The accompanying [proof note](proof-note.md)
distinguishes the formalized integer formulas from analytic and mod-3
corollaries not machine-checked in this release. It also credits earlier
two-one classification work by Mandelshtam. No mathematical priority or
human peer review is claimed.

Lean 4.19.0 and bundled Std suffice. The [independent replay](independent-replay.log)
rebuilt all 21 modules in a fresh output directory, with warnings treated
as errors, and checked the main theorems' dependencies. The only axioms used
are propext, Classical.choice and Quot.sound.

    cd two-one-counts
    sha256sum -c SHA256SUMS
    bash replay.sh

The frozen source bundle had SHA-256
5dfd7d7e876b06ef55fac061123ccf66d1ee3c2a9cbc33ad005637fd2560d201.
The independent replay log has SHA-256
e5e35b62e825e13194ae8309c4ffe2a5c5d2bf78a0392e661aade8964cbd3065.
