# Exact Ulam membership after one flip of an alternating word

**AI-generated mathematical result and Lean 4 formalization.** The proof was
independently replayed from source by a separate AI verifier. This contribution
does not establish priority or solve full-language modular equidistribution.

## The theorem

A binary Ulam word is a single letter, or a word with exactly one proper
ordered cut into two *distinct* shorter Ulam words. Let $a,b$ be arbitrary
nonnegative integers and $n=a+b+1$. Start with either length-$n$
alternating binary string and flip its bit at zero-based index $a$.

The resulting string is a Ulam word **if and only if**

- $n$ is not 2 modulo 3, and
- $a$ and $b$ have no common set bit, i.e. `a & b = 0`.

The formally proved statement is `AltDefect.alternating_single_flip` in
`AltEnd.lean`:

```lean
theorem alternating_single_flip (s a b : Nat) :
    ulam (word s (a+b+1) a) =
       (if (a+b+1)%3=2 then false else noCarry a b)
```

Here `s` selects the parity of the alternating background, `word` is
its literal Boolean list with the specified bit flipped, `ulam` is the
recursive unequal-factor membership predicate from the existing repository,
and `noCarry a b` is defined as `(a &&& b) == 0`.

## Mathematical proof outline

Complementing all bits bijects valid cuts, so both alternating backgrounds
agree. An unperturbed alternating word is Ulam exactly at lengths 1 and 2:
at length 3 both cuts work, at 4 the potential middle cut has equal factors,
and longer lengths follow by induction.

Let $F_n(i)$ be the one-flip membership indicator, extended by zero
outside valid indices. For $n\ge5$ a valid cut leaves the unflipped
alternating factor on one outside end, necessarily of length 1 or 2.
The four candidate cuts are distinct and have unequal child lengths.
Count the true indicators
`F_(n−1)(i−1), F_(n−1)(i), F_(n−2)(i−2), F_(n−2)(i)`;
membership is exactly-one, not parity in general.

The first four indicator rows are 1, 00, 101, 1111. Group the row polynomials
over the binary field by length modulo three. In residue 0 the preceding
row is zero; the recurrence is multiplication by $1+X^2$ from two
lengths back. In residue 1 the row two lengths back is zero and the
recurrence is multiplication by $1+X$ from the preceding row. In
residue 2 the four true-count terms are
$u\mathbin{\mathrm{xor}}v$, $v\mathbin{\mathrm{xor}}w$, $u$, and $w$.
Their integer sum is always even, never exactly one. Induction thus
gives the zero polynomial in residue 2 and $(1+X)^{n-1}$ in the
other residues. The binary Pascal/no-carry criterion identifies its
coefficient at $a$ as one precisely when `a & b = 0`.

The full Lean proof checks the literal recursion, distinct-factor condition,
short lengths, and boundaries. As a mathematical corollary of the membership
formula, the count of accepted flips of either fixed background is zero
for $n\equiv2\pmod3$ and $2^{\operatorname{popcount}(n-1)}$ otherwise.

## Replay

Install official Lean **4.19.0** and run:

```sh
sha256sum -c SHA256SUMS
LEAN_BIN=/absolute/path/to/lean bash replay-alt.sh
```

The script copies only six source modules into a new temporary directory,
compiles sequentially with warnings treated as errors, and does not use
pre-existing project oleans or Mathlib. The author and independent
replay logs are provided. The independent log elides only the lengthy
printed proof term; it retains all six successful builds, the theorem type
and axiom output. The theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`. No sorry or additional axiom is used.

The unmodified `upstream-lite/Growth.lean` and `Digits.lean` come from
the repository's existing root modules at commit
`e1355871757f9fcce0de0cb6a04ff00ed3e56dc8`.
`AltComplement.lean` adapts the existing complementation argument
from `sparse-mod3/ComplementResidues.lean` to a separate namespace.

## Scope and references

The ordinary single-one criterion on a constant background is known:
Bade, Cui, Labelle, and Li, *Ulam Sets in New Settings*,
https://arxiv.org/abs/2008.02762. This theorem instead treats one flip
on the alternating background, including its additional length-modulo-3
restriction. In the same paper, Theorem 3.9 establishes eventual
periodicity for fixed prefixes followed by appropriate periodic tails.
That result already implies eventual periodicity for a fixed flip position
and a varying alternating suffix; it does not state the two-parameter
exact formula above.

Related primary sources include Mandelshtam,
[*On Fractal Patterns in Ulam Words*](https://doi.org/10.1016/j.aam.2025.102954)
(two ordinary ones), and Adutwum et al.,
[*Distributions of Ulam Words up to Length 30*](https://math.colgate.edu/~integers/z102/z102.pdf)
(two constant runs and a fixed alternating core padded with zeros). In the
accessible primary texts inspected, the full alternating one-flip criterion
was not found. This was not an exhaustive priority search; an identified
2025 honors thesis was not accessible in full. We make no claim of first
discovery.

This is a special word family, not a result about the relative
frequencies of all binary Ulam words. No multi-flip or full-language limiting result is claimed as formalized by this package.

## Verified extensions

- [Exact fixed-column period and count](COLUMNS.md). For fixed left length `a`, with bit length `d` and population count `h`, the least positive eventual period in the right length is `3*2^d`, and exactly `2*2^(d-h)` entries in its first period are true.
- [Alternating-flip integer Hankel matrix](MATRIX-LEAN.md). At even bit width `k`, its `2^k` by `2^k` integer action is bijective; at odd width it has an explicit nonzero integer kernel. The characteristic-two extension below proves the odd kernel exactly.

Rebuild all eight source modules from scratch:

```sh
sha256sum -c SHA256SUMS-EXTENSION
LEAN_BIN=/absolute/path/to/lean bash replay-matrix.sh
```

`CLEAN-MATRIX.log` and `independent-matrix-replay.log` record separate clean replays. Each main theorem uses only the three standard Lean axioms. Both extensions are AI-generated and independently checked.


## Characteristic-two extensions

- [Exact odd-width F₂ kernel](CHAR2.md): the original matrix at odd bit width `k` has an explicit linear kernel parametrization by `2^(k-1)` arbitrary binary coordinates; formal kernel cardinality is `2^(2^(k-1))`. Rank–nullity gives rank `2^(k-1)` over F₂.
- [Jordan form after row reversal](CHAR2-JORDAN.md): writing `N=JM` for the matrix obtained by reversing rows, for `k>=1` the Lean proof gives an explicit linear similarity to a direct sum of `2^(k-1)` two-dimensional Jordan blocks, with eigenvalue 0 when `k` is odd and 1 when `k` is even. At `k=0`, the matrix is the identity. Row reversal is not similarity: no Jordan claim is made for the unreversed matrix M.

These are AI-generated formalizations, independently rebuilt from 12 source modules, no cached project oleans, Lean 4.19.0 official release.

```sh
sha256sum -c SHA256SUMS-CHAR2-JORDAN
LEAN_BIN=/absolute/path/to/lean bash replay-char2-jordan.sh
```

Author and independent replay logs are included. All named main results depend only on the three standard Lean axioms. No assertion of novelty, full-language modular equidistribution or odd-characteristic rank is made in this extension. Rational rank is covered separately below.


## Exact rational rank

[Odd-width rational kernel and rank](RATIONAL-RANK.md): for `k=2d+1`, the actual unreflected Ulam matrix has an explicit additive, rational-scalar-preserving bijection between its rational kernel and `C(k,d)` free rational coordinates. Thus rank–nullity gives rational rank `2^k-C(k,d)`. The integer up-operator similarity applies to the row-reversed matrix only. No Smith normal form or Jordan form of the unreflected matrix is claimed. The formal endpoint is a rational vector quotient equivalence, not a mathlib matrix-rank declaration.

```sh
sha256sum -c SHA256SUMS-RATIONAL
LEAN_BIN=/absolute/path/to/lean bash replay-rational.sh
```

The AI-generated proof was independently rebuilt from twenty source modules with zero cached project oleans, using official Lean 4.19.0. Both replay logs are included. All main statements depend only on the three standard Lean axioms.
