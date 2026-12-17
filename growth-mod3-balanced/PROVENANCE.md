# Provenance and verification scope

This directory adds a balanced witnessed subfamily modulo 3 on top of the
cutoff-13 growth construction at Ulam repository revision
da96e7edfd99cea3d51200440294e48b0acd8f2d. It uses the original distinct-cut
Ulam definition and its already published safe-state graph and weighted
path bound. See the existing growth/README.md for its literature and
safe-tail attribution. The finite suffix search, exact residue potential,
certificate and Lean proof for this additional result were developed
with AI assistance. No novelty or priority claim is made.

The supplied proof archive contents are byte-for-byte those of the frozen
candidate, whose source-only ZIP SHA-256 is
8eb44d014b0d82a0de914d2e9822ef0718e1da2d5f843bf8d09f466ee5da6ca1.
See [independent verification](CHECKED.md) for the separate replay.
The author rebuilt the pinned original growth modules and the new proof
under official Lean 4.19.0 (6caaee842e94), warnings as errors. The theorem
UlamGrowth.BalancedSuffix.balanced_growth uses only propext,
Classical.choice and Quot.sound. No human peer review, exact-language
density result, or resolution of U3 is asserted.
