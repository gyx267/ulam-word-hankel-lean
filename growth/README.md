# Binary Ulam words: an eventual exponential lower bound with base 1.142

The unconditional Lean theorem `UlamGrowth.binaryUlamGrowth1142From149` in `Final.lean` states that for every natural number n at least 149,

    1142^(n - 149) <= 1000^(n - 149) * countUlam n.

Thus there are at least (1.142)^(n-149) binary Ulam words at each such length.
The theorem `UlamGrowth.acceptedWords_spec` checks that the enumeration counts
each word of length n satisfying the standard binary Ulam recursion exactly once.
This does not solve the density conjecture.

## Replay

Use Lean 4.19.0 (commit 6caaee842e94); this uses only Lean's bundled Std.
Run `bash replay.sh`, or set `LEAN` to your absolute Lean executable.
All finite numeric and edge shards are kernel-checked by `decide +kernel`.
No Python is needed to replay the supplied Lean source. The included Python
programs are optional, untrusted generators of the finite inputs and sharding.
If experimenting with them, pass the path to a disposable copy of this directory;
they rewrite generated files there.
An independent replay that starts without .oleans may take several minutes.
The final axiom audit reports only propext, Classical.choice, and Quot.sound.

## Mathematical method

The hereditary safety cutoff is 13: if no internal tail factor has lengths
13 through 24 and satisfies Ulam membership, longer such factors are ruled
out by induction. The 23 trailing bits and 12 recent prefix membership flags
then determine each safe one-bit transition. The weighted certificate uses
638 states and 738 label-verified edges. The integer weights satisfy
1142 times a state's weight <= 1000 times the sum of outgoing weights.
All states have a certified return to the seed state of length at most 40.
Paths with the same length but different labels give different binary words;
the return path and old accepting pads fill out each desired length.
A packed finite table of 5,359 words is certified against the literal shorter-
factor recursion; it supplies fast membership values for the edge checks.
None of these intermediate certificate properties is an assumed axiom of
the final theorem.

## Attribution

The safe-tail method and the seed and small padding words are from Alexey
Kravatskiy's *Exponential growth of binary Ulam words at every sufficiently
large length* (December 6, 2026):
https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/ulam-words-exponential-growth .
The base here improves the approximately 1.100276 bound from that result.
The cutoff-13 weighted certificate, packed truth verification and Lean proof
here were independently written; no upstream Lean source was copied.
The standard definition is from Bade, Cui, Labelle and Li (2020), and the
growth and density questions are discussed by Adutwum et al. (2025),
https://arxiv.org/abs/2410.01217 .
