# Balanced exponential subfamilies modulo 6

AI-generated proof and Lean formalization, checked with official Lean 4.19.0.
For each n ≥ 155, there are six equally large, pairwise disjoint lists of distinct
length-n binary Ulam words, one in each ordinary numerical residue modulo 6.
Each list has at least 1.142^(n−155) members, with that bound stated in Lean by
clearing denominators. This is about joint residue classes of the same words;
it is not inferred from separate modulo 2 and modulo 3 counts. The lists can omit
other Ulam words, so the theorem does not determine limiting relative frequencies.
The cutoff is sufficient, not claimed optimal.

The endpoint is `UlamGrowth.BalancedSix.balanced_growth` in
[`BalancedSixFinal.lean`](BalancedSixFinal.lean). The finite certificate comprises
2,138 rows in 17 shards. See [the construction notes](README-Mod6.md) and
[the independent replay](CHECKED.md).

From the repository root, with the pinned toolchain available:

```sh
bash growth-mod6-balanced/replay_balanced6.sh growth
```

The script builds in a fresh temporary directory and checks the included source
manifest. The optional Python generator is not part of the trusted proof.
