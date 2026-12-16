
# Exponentially many binary Ulam words in every residue class modulo 48

**Lean-checked result.** For every natural \(n\ge114\) and residue \(0\le r<48\), there are at least \(2^{\lfloor (n-114)/44\rfloor}\) distinct binary Ulam words of length \(n\) with numerical value congruent to \(r\) modulo 48. The exact Lean statement constructs a collision-free list of precisely that many words; it is a lower bound on the entire residue class, not an equality. A separate theorem gives the weaker bound with 96 in the denominator.

The proof uses the same literal distinct-cut recursion as the included, previously audited modulo-48 coverage package. The 12-bit and 32-bit safe return loops A and B come from [Alexey Kravatskiy's exponential-growth certificate](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/combinatorics/ulam-words-exponential-growth/solution.md). The two blocks AB and BA both have length 44, are different, and have equal effects on the bounded-memory state and the numerical residue modulo 3. After choosing a seed and end for a target residue, reserve 56 or more bits of ordinary 12/32-loop padding and put k independently chosen blocks in the rest. Comparing the fixed-width first blocks and recursing gives injectivity. The final suffix fixes the contribution modulo 16. Both congruences hold on each constructed word, not only as marginal distributions. Complementation, when needed, preserves literal Ulam membership and is injective.

Entrypoints: Mod48Multiplicity.lean, namespace UlamMod48Multiplicity, theorems mod48_multiplicity and mod48_multiplicity96. Run with Lean 4.19.0 (commit 6caaee842e94, no Mathlib): LEAN_BIN=/path/to/lean bash replay_multiplicity.sh. It uses fresh compiled modules, verifies both manifests, treats all warnings as errors, and checks the axiom dependencies. The endpoints use only Lean's standard propext, Classical.choice and Quot.sound. There is no custom axiom, sorry, or native_decide proof.

This is **absolute multiplicity**, not asymptotic equidistribution (U3), not a modular discrepancy bound, and not a proof for arbitrary moduli. No publication priority is claimed.

