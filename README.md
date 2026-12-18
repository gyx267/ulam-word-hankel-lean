# Binary Ulam words: Lean 4 proofs

This repository contains twenty Lean 4.19.0 formalizations:

1. **[Single-one Hankel submatrices](#single-one-hankel-submatrices).** For each width `k`, the integer matrix indexed by `0 <= a,b < 2^k` has trivial kernel. Its entries test whether `0^a 1 0^b` is Ulam. Reproduce with `bash check.sh`.
2. **[Eventual coverage modulo 48](mod48/README_Mod48.md).** For every length `n >= 114` and residue `0 <= r < 48`, some length-`n` binary Ulam word has binary value congruent to `r` modulo 48. Reproduce with `(cd mod48 && bash replay_mod48.sh)`. This proves existence in each residue class, not asymptotic equidistribution. The cutoff is not claimed to be optimal.

3. **[Exponential counting lower bound](growth/README.md).** For every length `n >= 149`, the number of distinct binary Ulam words is at least `1.142^(n - 149)`. Reproduce with `(cd growth && bash replay.sh)`. This is a uniform lower bound across lengths, not an asymptotic density estimate.

4. **[Counting within each residue modulo 48](mod48-multiplicity/README.md).** For every length `n >= 114` and residue `0 <= r < 48`, there are at least `2^floor((n - 114)/44)` distinct Ulam words of that length and residue. Reproduce with `(cd mod48-multiplicity && bash replay_multiplicity.sh)`. This is a lower bound in each class, not a limiting relative frequency.

5. **[The first two numerical gaps](initial-gaps/README.md).** For every length `n >= 6`, the first two gaps are `(1,2), (2,3), (1,3), (2,1)` according as `n % 4` is 0, 1, 2, or 3. Reproduce with `(cd initial-gaps && bash check.sh)`. This is a formalized corollary of known sparse-word membership criteria, not a claim about the distribution of all gaps.

6. **[Balanced exponential subfamily modulo 3](growth-mod3-balanced/README-Balanced.md).** For every length n ≥ 153 there are three pairwise disjoint lists of equal size N, one in each residue class modulo 3, such that N ≥ 1.142^(n−153). This gives a lower bound in each whole residue class, not equidistribution of the whole Ulam language. Reproduce with bash growth-mod3-balanced/replay_balanced.sh growth.

7. **[Exact counts for words with two ones](two-one-counts/OVERVIEW.md).** An integer recurrence counts all Ulam words of each length with exactly two ones; formalized dyadic closed forms follow. This is a sparse-layer count, not a full-language density or equidistribution result.

8. **[Balanced exponential subfamilies modulo 6](growth-mod6-balanced/OVERVIEW.md).** For each length n ≥ 155, choose six equally large, pairwise disjoint lists of distinct Ulam words, one in each numeric residue modulo 6, with at least 1.142^(n−155) words in each. This is a joint residue result, not a limiting frequency of the whole language.

9. **[Balanced exponential subfamilies at all moduli not divisible by 4](growth-moduli-not-div-four/README.md).** For each positive such modulus, every sufficiently large length has equally large lists of distinct Ulam words, one per numerical residue, each growing at least as fast as 1.142^(n−L) for a sufficient length offset linear in the odd part of the modulus. This generalizes a subfamily construction, not limiting frequencies of all words.

10. **[Smaller explicit offsets for moduli 5, 7 and 9](growth-fixed-q-balanced/OVERVIEW.md).** The sufficient offsets in these three cases are 539, 731, and 347, respectively.

11. **[Exact mod-3 counts in the sparse Ulam layer](sparse-mod3/OVERVIEW.md).** The residue counts are computed exactly for words with one or two copies of the rarer digit; their center fraction is at most 4/n. This says nothing about the limiting distribution of all Ulam words.

12. **[Balanced exponential subfamilies at all moduli not divisible by 32](growth-moduli-not-div-thirtytwo/README.md).** This covers moduli with up to four factors of 2, with a sufficient length offset linear in the odd part. It does not assert that the entire language is equidistributed.

13. **[One flipped bit on an alternating background](alternating-single-flip/README.md).** For either alternating binary background of length n = a+b+1, flipping the bit at index a yields a Ulam word exactly when n is not 2 modulo 3 and a & b = 0. AI-generated proof, independently rebuilt with Lean 4.19.0 from six source modules. This is an exact special-family membership criterion, not a theorem about full-language equidistribution.

14. **[Exact alternating-flip fixed-column periods and period counts](alternating-single-flip/COLUMNS.md).** The least positive eventual period for fixed left length `a` is `3*2^bitlength(a)`, and the first period contains exactly `2*2^(bitlength(a)-popcount(a))` accepted words. The result holds from index zero.

15. **[Alternating-flip Hankel matrix parity](alternating-single-flip/MATRIX-LEAN.md).** The integer matrix action at even bit width `k` is bijective; at odd width it has an explicit nonzero integer kernel. Exact odd ranks in characteristic two are handled in the next extensions. Rebuild with `bash alternating-single-flip/replay-matrix.sh`.

16. **[Exact characteristic-two kernel](alternating-single-flip/CHAR2.md).** For odd bit width `k`, the original alternating-flip matrix over F₂ has an explicit linear kernel parametrization with `2^(k-1)` free coordinates and exactly `2^(2^(k-1))` kernel vectors. Thus its F₂ rank is `2^(k-1)` by rank–nullity; the Lean result is the explicit equivalence and cardinality.

17. **[Characteristic-two Jordan form of the row-reversed matrix](alternating-single-flip/CHAR2-JORDAN.md).** For `k >= 1`, reversing the rows gives a matrix explicitly similar to `2^(k-1)` two-by-two Jordan blocks, with eigenvalue 0 for odd `k` and 1 for even `k`. For `k=0` it is the identity. This Jordan statement concerns the row-reversed matrix, not the original matrix. The AI-generated proofs were independently rebuilt from twelve sources using Lean 4.19.0.

18. **[Exact odd-width rational rank](alternating-single-flip/RATIONAL-RANK.md).** At odd bit width `k=2d+1`, the original alternating single-flip matrix has a linear bijection between its rational kernel and `C(k,d)` freely assignable rational coordinates. The rational rank is therefore `2^k-C(k,d)` by rank–nullity. Lean checks the explicit quotient-space parametrization rather than a call to a matrix-rank API. AI-generated proof, independently replayed from twenty source modules with Lean 4.19.0.

19. **[Full-language seventeen-length average density bound](density-window17/README.md).** For every length `m≥17`, the mean of the densities of all binary Ulam words at lengths `m,…,m+16` is at most `139229/278528 ≈ 0.49987434 < 1/2`. An arbitrary-length interval bound gives the same upper Banach mean. Full AI-generated, 84-module Lean 4.19.0 proof independently rebuilt from source, with all 65,536 finite capacity values also recomputed by a different algorithm. This is not a pointwise density bound or modular equidistribution. The complete reproducible source is in the compressed archive linked in the proof folder.

20. **[Exact ordinary 64-bit Markov-type census](markov64/README.md).** On all ordinary 64-bit words, there are 4034 nonempty first-order types and 2052 words belonging to residue-frozen types. The nonfrozen types have sharp mean-character modulus squared at most 7/16. Also formalizes a general symmetric directional exit identity. AI-generated, independently rebuilt from 75 Lean sources; the census is not a result about Ulam acceptance or its asymptotic equidistribution.

## Single-one Hankel submatrices

**Theorem.** Fix k ≥ 0. Form the square matrix indexed by integers
0 ≤ a,b < 2^k whose (a,b) entry is 1 if the binary word 0^a 1 0^b is Ulam,
and 0 otherwise. Its action on integer vectors has trivial kernel.

Here Ulam means that the two singleton words are accepted and every other
word is accepted exactly when it has one cut into two distinct, nonempty,
already accepted words. Lean proves the single-one criterion from this
literal recursive definition, not as an axiom: the entry equals 1 precisely
when a and b have no common set bit. Processing the lowest bits gives the
block form [[H,H],[H,0]] from the smaller-width matrix H. The two block
rows determine both halves of the input.

The theorem checked in Lean is the integer-vector assertion, with explicit
finite indexing. Over the rationals any nonzero kernel vector could be
scaled by a common denominator to give a nonzero integer vector, so these
square matrices also have rational rank 2^k. They occur as submatrices of
the word-membership Hankel matrix, with prefix 0^a 1 and suffix 0^b.
Consequently its rational rank is infinite. These last linear-algebra
consequences are given mathematically here, not advertised as Lean theorems.

## Reproduce

Install the official Lean 4.19.0 distribution or use elan with the pinned
`lean-toolchain`. Run `bash check.sh` (or set `LEAN_BIN` to the compiler
path). The root script builds the Hankel formalization with warnings treated as errors and
prints the axiom dependencies of the main lemmas. No Mathlib dependency.
No `sorry` or custom axioms are used. The theorem and index lemmas use only
standard Lean foundations as listed by the verifier.

- `Growth.lean`: standalone excerpt of the recursive definition, equation,
  and valid-cut lemma independently written by the Ulam Growth subagent.
  Includes no copied third-party formal proof.
- `Digits.lean`: no-common-bit characterization of two-dimensional
  Pascal XOR recurrences with constant boundary values.
- `Hankel.lean`: explicit block argument for the integer trivial kernel.
- `SingleOne.lean`: literal Ulam criterion, index bijection, and literal
  Hankel trivial-kernel theorem.

## Background and limits

The single-one criterion is known: Bade, Cui, Labelle, and Li,
*Ulam Sets in New Settings*, https://arxiv.org/abs/2008.02762; see also
Mandelshtam, *On Fractal Patterns in Ulam Words*, Proposition 2.3,
https://doi.org/10.1016/j.aam.2025.102954. Priority of the rank corollary
has not been established. This package does not solve any general density,
consecutive-gap, or modular-equidistribution conjecture for Ulam words.
