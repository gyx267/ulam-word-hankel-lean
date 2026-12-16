# The first two numerical gaps in binary Ulam words

An n-bit binary word is interpreted as a nonnegative integer, most significant
bit first, allowing leading zeroes. For every n ≥ 6 the first three Ulam values,
and hence the first two consecutive gaps, are:

| n mod 4 | first three values | first two gaps |
| --- | --- | --- |
| 0 | 1, 2, 4 | 1, 2 |
| 1 | 1, 3, 6 | 2, 3 |
| 2 | 1, 2, 5 | 1, 3 |
| 3 | 1, 3, 4 | 2, 1 |

Theorems `UlamEndpoint.firstThree_classification` and
`UlamEndpoint.initial_gaps` start with the literal recursive Ulam criterion.
The former classifies every integer from zero through the indicated third
value; the latter verifies each consecutive interval contains no accepted
word, and that there is no accepted value below 1.

Only the small values 0 through 6 are needed. For padded two- and three-bit
tails, any cut inside the initial all-zero run can contribute only when that
cut removes one leading zero. The remaining two or fewer cuts yield the
short parity recurrences independently checked here.

Run `bash check.sh` with the pinned Lean 4.19.0 (e.g. via elan); or set
`LEAN_BIN` to an absolute path for that compiler. Builds fail on warnings.
There is no Mathlib dependency, no `sorry`, and no custom axioms. The
printed endpoint dependencies are Lean's standard foundations.

The one-1 membership result is classical: Bade, Cui, Labelle and Li,
*Ulam Sets in New Settings*, https://arxiv.org/abs/2008.02762; it is
reproved in the supporting files from the literal definition. Mandelshtam,
*On Fractal Patterns in Ulam Words*, https://arxiv.org/html/2211.14229
(Section 2, Lemma 2.3), records the previously known two-one cases with
zero or one intervening zero and credits Bade et al. The endpoint table
is a formalized corollary of these known sparse-word criteria; the code
independently derives the needed cases by elementary cut counting.
Adutwum et al., *Distributions of Ulam Words up to Length 30*,
https://arxiv.org/abs/2410.01217, Section 5, consider the empirical
distribution of all gaps and the mean. This endpoint calculation concerns
only two gaps at each length; it does not imply their empirical distribution
converges or fails to converge. Novelty of this endpoint calculation has
not been established. No third-party Lean proof source is included.
