# Balanced exponential subfamilies at every positive modulus not divisible by 4

AI-generated proof and Lean formalization, independently recompiled using official
Lean 4.19.0, Std only.

For every positive integer m not divisible by 4, write q for its odd part (q=m
when m is odd; q=m/2 otherwise). There exists L ≤ 155 + 140q(q−1) such that, at
each length n ≥ L, there are m pairwise disjoint lists of distinct binary Ulam
words with the same number N of entries. Each list contains only words of length n
in its designated ordinary numerical residue modulo m. Moreover,
N ≥ 1.142^(n−L). This is a lower bound for each entire residue class, not a
limiting frequency or an upper bound for that class. The threshold is sufficient
and not claimed optimal. Moduli divisible by 4 are outside this theorem.

The main Lean endpoint is
[`UlamGrowth.OddDouble.balanced_growth_not_divisible_by_four`](double/OddDoubleFinal.lean).
For positive odd q > 1, the [odd specialization](odd/OddUlamFinal.lean) also
has a standalone endpoint. The even case matches numerical parity and the
residue modulo q for the **same** word. It does not combine marginal counts.

## Improved linear bound

The same result holds with **L ≤ 155 + 140(q−1)**, replacing the quadratic
sufficient bound above. See [the four-module linear improvement](linear/README-Linear.md)
and its [independent Lean replay](linear/independent-replay.log). The linear
endpoint is `UlamGrowth.OddDoubleLinear.balanced_growth_not_dvd_four_linear`;
the bound is not claimed optimal. The growth, mod-6, odd, and twice-odd
dependencies are unchanged. Add `--linear` to the replay command below to build
the four supplemental files as well.

Reproduce from the repository root with the pinned Lean 4.19.0 toolchain:

```sh
bash growth-moduli-not-div-four/replay.sh
```

This builds the growth base, the mod-6 dependency and nine new modules in a
temporary directory. The independent reviewer rebuilt all nine new modules
in fresh output directories against the source-verified independent base and
mod-6 outputs. The printed endpoint axioms are only `propext`,
`Classical.choice`, and `Quot.sound`.

- [Odd construction notes](odd/README-Odd.md) and [independent log](odd/independent-replay.log).
- [Parity extension notes](double/README-Double.md) and [independent log](double/independent-replay.log).
- Independent log SHA-256 (odd): `36f76dbc1b175f9e0a4eff7a5fb5c4dd43d19d814d3b0202201bf85d03cc2715`.
- Independent log SHA-256 (extended): `2c1adcecafa6f527ba0a7fe157b019400b0049f27504a2fd29da129da4e28747`.
