# All binary Ulam words: a strict bound on average density

**AI-generated mathematics and Lean 4.19.0 formalization.** Independently
rebuilt from all 84 source modules, and separately recomputed by a different
finite optimizer. No claim of priority.

Let `A(n)` count all binary Ulam words of length `n`, including those with
leading zeroes. Here a singleton is accepted and a longer word is accepted
exactly when it has one ordered cut into two distinct nonempty accepted words.
Write `d(n)=A(n)/2^n`.

For every integer **m ≥ 17**,

    (d(m) + … + d(m+16))/17 ≤ 139229/278528
                             = 0.4998743393841912… < 1/2.

The exact integer inequality proved in Lean is

    sum(i=0..16) 2^(16-i) A(m+i) ≤ 556916·2^m.

The second top-level Lean theorem gives a bound for arbitrary-length
intervals, charging the initial and remaining positions at most density one.
As a mathematical corollary, the upper Banach average (limit superior of the
supremum over starting positions as the interval length goes to infinity)
is at most the same constant. No separate Lean limit theorem is claimed.

This is a **full-language average** bound, not merely a bound on a subfamily
and not just a finite-range calculation. It does not give the same bound on
each individual density, show density tending to zero, or prove modular
equidistribution.

## Complete executable proof

[Download the complete 84-source archive](Window17-Unconditional-Lean419-r2.zip)
(SHA-256 `afb3cca5b333ae230b5a235c37f2db3d967dd1e11caf404c942b71bc9ba016a8`).
The archive stores the large, compressible Lean certificates as ordinary
source text when extracted; it contains no project oleans or binary theorem
artifacts. The separate `statements/` directory is a convenience copy
of the final statements and counting definitions; compile from the full
archive, not from these excerpts.

With official Lean 4.19.0 (commit `6caaee842e94`) installed:

```sh
sha256sum Window17-Unconditional-Lean419-r2.zip
unzip Window17-Unconditional-Lean419-r2.zip -d window17
cd window17
LEAN=/absolute/path/to/lean sh replay.sh
```

Replay checks the SHA-256 manifest and rebuilds every source in a temporary
empty directory, using bundled Std/Init only, sequentially and with warnings
as errors. The two main theorems are `uniform_seventeen` and
`arbitrary_long_window`. Both depend only on the standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`. No sorry, native_decide, or
additional axioms.

## Why a finite certificate handles all lengths

For a fixed 16-bit block followed by an arbitrarily long tail of length
m ≥ 17, mark the 17 positions whose remaining suffix is Ulam. Draw an arc
i→j if the short substring between positions i and j is Ulam. A marked
position cannot have two marked outgoing neighbors, since that would give
two different valid cuts. The long-side length is at least 17, so neither
cut has equal children.

For each of the 65,536 short blocks, bound the maximum possible mark count
using only the short arcs just defined. The arc data are verified from the
literal Ulam recursion, and the upper-capacity branch proof is checked in
Lean. Their sum is at most 556,916. Averaging over all tails and clearing
powers of two yields the claimed inequality *for every* starting length
m ≥ 17.

## Independent verification

[Audit narrative](audit/INDEPENDENT-AUDIT.md),
[full clean source replay](audit/replay.audit.log), and
[independent finite optimizer](audit/independent17.cpp) with its
[output](audit/numeric.independent.log). All 84 modules built from scratch.
The independent optimizer uses a different algorithm (9+8 vertex split and
ternary max-zeta), and exactly reproduces every one of the 65,536 finite
capacities, not merely the sum. See the audit narrative for reproducible
commands.

Related primary literature: Bade et al., *Ulam Sets in New Settings*,
https://arxiv.org/abs/2008.02762; and Adutwum et al., *Distributions of Ulam
Words up to Length 30*, https://math.colgate.edu/~integers/z102/z102.pdf .
No first-discovery claim is made. The stronger bilateral numerical bound
0.495001220703125 is not claimed proved or included as a theorem here.
