# Eventual surjectivity of binary Ulam words modulo 48

## Exact checked theorem

`UlamMod48.eventual_mod48_surjectivity` proves that for every integer length \(n\ge114\) and every residue \(0\le r<48\), there is a binary word \(w\) of length \(n\), accepted by the literal Ulam recursion, with binary numerical value \(r\bmod48\). The cutoff is explicit, not asserted to be optimal.

Acceptance uses two distinct nonempty Ulam factors and exactly one valid ordered cut, with the two single letters as initial words. Leading zeros are allowed in words and are counted in the length.

**Scope:** this is eventual coverage of all residue classes, not asymptotic equidistribution, a bound on modular discrepancy, a statement for arbitrary moduli, or a density/gap conjecture resolution. The separate exponential strengthening in the project notes is not included in the checked endpoint.

## Proof outline

1. \(S=\texttt{110110010110100110010}\) and two safe loops \(A\) and \(B\) of sizes 12 and 32, respectively, come from Alexey Kravatskiy's binary-Ulam exponential-growth certificate. A safe word has no length 11–20 Ulam factor strictly after its first letter; hence none of length at least 11. A last-19-bit / last-ten-prefix flag state completely controls the transfer of any safe extension.
2. Twelve explicitly verified seeds share the state of \(S\), one for every pair (length modulo 4, value modulo 3). All lengths are at most 38. Eight verified safe accepting endings, all at most 20 bits, represent one class from every complementary pair modulo 16.
3. Fix a target residue modulo 48, and first select an ending and, if necessary, final bitwise complementation to achieve its mod-16 component. The seed class modulo 3 provides the other component after accounting for that ending and complement. Its length class modulo 4 is chosen so the remaining padding is divisible by 4. For \(n\ge114\), the needed padding is at least 56. Every multiple of 4 at least 56 is a nonnegative combination of 12 and 32.
4. Both loops have value 0 modulo 3 and even length, so pumping them maintains the required mod-3 component. The state and ending fix the mod-16 component. The two residues for the same actual word give the target modulo 48.

## Reproduction

Lean 4.19.0, no Mathlib. Run `LEAN_BIN=/path/to/lean bash replay_mod48.sh` (or `bash replay_mod48.sh` if that compiler is on PATH). The replay uses a fresh module directory, sets warnings to errors, checks the 22 finite modules, and checks the full endpoint. The proof uses kernel-reduced `decide +kernel`, no `sorry`, no `native_decide`, no custom axioms. The theorem's axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`, all standard Lean axioms.

Each ending/seed/loop certificate supplies a finite substring table. Lean checks its entries against the literal recursion; the independent table generator is not trusted as an axiom or proof step. The more general state-transfer argument is proved symbolically, without finite-length extrapolation.

## Prior work and provenance

- Bade, Cui, Labelle and Li, [*Ulam sets in new settings*](https://math.colgate.edu/~integers/u102/u102.pdf), INTEGERS 20 (2020), #A102.
- Adutwum et al., [*Distributions of Ulam Words up to Length 30*](https://arxiv.org/abs/2410.01217), INTEGERS 25 (2025), #A102. This work supplies the broader motivation on modular equidistribution, not the present proof.
- Alexey Kravatskiy, [*Exponential growth of binary Ulam words at every sufficiently large length*](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/combinatorics/ulam-words-exponential-growth/solution.md), 6 December 2026. The mathematical seed \(S\), repeatable loops \(A,B\), and bounded-memory construction were used with attribution. Lean code here is independently implemented.

Targeted source searches did not identify this exact modulo-48 statement, but this is not an assertion of publication priority.

