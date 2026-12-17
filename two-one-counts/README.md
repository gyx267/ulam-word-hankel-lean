# Exact binary Ulam counts with two ones (Lean 4.19.0)

AI-generated mathematics and formalization. This is a private verification
package, with no claim of priority, publication, or novelty. The
subject is a single sparse layer of the binary Ulam language.

## What was proved

A binary word of length one is Ulam. A longer word is Ulam iff it
has exactly one cut into distinct nonempty Ulam words. Let \(T(n)\)
count the length-\(n\) Ulam words with exactly two ones, with leading
zeros counted as letters. The proofs now use this literal word rule.

**literal_eq_value** proves for every natural \(n\) that \(T(n)\)
equals the corrected digit recurrence. **literalCount_concrete** and
**literal_weight2_ulam_spec** verify that this is a duplicate-free
count over precisely the intended words, not just over a selection
of distributions or lengths.

With \(H_0=0\), \(H_1=1\) and \(H_{k+2}=8H_{k+1}-13H_k\), the
three exact consequences in CompletedLiteralBridge.lean are
\[
\begin{aligned}
\sum_{n=1}^{2^{k+1}}T(n)&=4H_k+(k-4)2^k-k+5 &&(k\ge1),\\
2T(2M)&=M^2+(k-1)M-2 &&(M=2^k,\ k\ge2),\\
T(2M-2)&=L^2+(k-1)L &&(M=2^k,\ L=2^{k-1},\ k\ge2).
\end{aligned}
\]
The \(H_k\) power representation uses integer coefficients of
\((4+\sqrt3)^k\); the Lean statements use no approximate radicals.
The cumulative count is asymptotically of order
\(N^{\log_2(4+\sqrt3)}\), as explained (not formalized as a real-limit
statement) in the accompanying mathematical note.

## Main formal dependencies

- Growth.lean and the unchanged single-one sources give the literal rule
  and the previously verified disjoint-mask test for a single 1.
- LiteralTwoOne.lean accounts for every valid cut, including the left
  and right boundary cuts and exact subtraction of an identical-half cut.
- RawHalving.lean through RawAggregate.lean identify the raw event
  recurrence at all indices.
- SameCutCarry.lean, RawNeighbor.lean, EvenBaseline.lean and
  ExceptionalDiagonals.lean prove the raw identical-cut count and the
  full outside-even exception classification from the literal recurrence.
- OddGapPairs.lean supplies the odd/even pairing. LiteralOddCount.lean,
  LiteralEvenExtras.lean and OneZeroCounts.lean count precisely the
  discarded or added classes at each length.
- CompletedLiteralBridge.lean links every length, including the small
  boundary cases, then applies the independently checked integer
  closed forms of SparseDigitAbstract.lean through SparseDigitEndpoints.lean.

The human proof uses [Mandelshtam’s classification and notation
comparison](https://arxiv.org/pdf/2211.14229#page=3) for attribution; no
external classification is assumed by the Lean proofs. Other references
and the mod-3 discussion are in proof-note.md.

## Reproduce

    sha256sum -c SHA256SUMS
    LEAN=/absolute/path/to/lean bash replay.sh

Requires Bash and Lean 4.19.0, commit
6caaee842e9495688c1567e78c0e68dbb96942aa, with only bundled Std.
The replay compiles 21 modules from source in a fresh temporary
directory, with warnings as errors. The main theorems use only the
standard axioms propext, Classical.choice and Quot.sound. See replay.log.

## Scope

Unlike the previous raw-bridge checkpoint, this package establishes
the full all-length equivalence to actual Ulam words with two ones.
It does **not** prove an assertion about the residue distribution or
density of the whole Ulam language. The analytic and mod-3 corollaries
in proof-note.md are not Lean-certified by this package.

