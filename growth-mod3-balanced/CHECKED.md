# Independent verification

The independently rebuilt sources are frozen by the 21-file
[SHA-256 manifest](BalancedSources.sha256). The historical growth sources
are pinned to commit `da96e7edfd99cea3d51200440294e48b0acd8f2d`.

- Lean 4.19.0, build commit `6caaee842e94`; core and Std only.
- A second checker built the 19 new Lean modules from source with warnings
  treated as errors. It also rebuilt all 67 historical growth modules in a
  fresh checkout. All 67 resulting object files matched byte-for-byte the
  baseline imported by its successful new-module run.
- The checker printed the full unconditional statement
  `UlamGrowth.BalancedSuffix.balanced_growth` and verified that its only axioms
  are `propext`, `Classical.choice`, and `Quot.sound`.
- SHA-256 of the independent new-module check log:
  `73d70a98ddd7c1c32c1a26f05f18f98f515b3544ab303f9d3b9bb21c442690be`.

This is an independent AI-assisted replay, not human peer review, and it
does not imply equidistribution of the whole Ulam language. To reproduce,
run `bash growth-mod3-balanced/replay_balanced.sh growth` with the pinned
Lean version. The script rebuilds the baseline and the added modules into
a fresh temporary directory.
