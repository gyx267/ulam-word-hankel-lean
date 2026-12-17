# Sharp constant for the sparse centered-residue bound
AI-authored Lean 4.19.0 supplement; not a claim of priority or a result about the full Ulam language.

Let D(n) count length-n Ulam words with exactly one or two ones, and E(n) count centered Ulam words among those with two ones. For n≥5, the complete sparse layer (at most two copies of the rarer letter) has center fraction E(n)/D(n), since complementing doubles numerator and denominator. No non-sparse words are used.

For M=2^k and k≥2, the Lean module checks:

| n | D(n) | 4D(n)−n E(n) |
|---|---|---|
| 2M | (M²+(k+3)M−2)/2 | 2(k+4)M−4 |
| 2M−2, L=M/2 | L²+(k+1)L | (4k+6)L |

Therefore the gap between 4 and n times the sparse center fraction is at most 4(k+4)/M on the first subsequence and (4k+6)/L on the second. Both vanish. The preexisting global bound n E(n)≤4D(n) implies that the global limsup is exactly 4 and no smaller coefficient in the bound c/n can hold eventually. The liminf is zero because E vanishes at every odd length. These elementary limit inferences are a mathematical corollary of the Lean identities, not themselves a Lean limit statement.

Configure LEAN_PATH to contain the compiled sparse-module base. The base was frozen in Ulam-Sparse-Mod3-Verified-Lean-4.19.0.tar.gz, SHA-256 3aa83558f583b3848f0f10fd17034305d92b41e579071f2aa49b9359dbfb15c4. Run: lean -o SparseSharp.olean SparseSharp.lean. This check compiles the new module against previously author-checked objects; it is not an independent replay of the base. No changes to the base or GitHub were made.

## Formal quantitative supplement
SparseSharpQuant.lean now proves the precise two upper bounds on the difference from 4 after clearing positive denominators. In notation above, it checks M(4D−nE) ≤ 4(k+4)D at n=2M and L(4D−nE) ≤ (4k+6)D at n=2M−2. The transformation into ratios follows by division, and the real analysis limit is still a paper corollary, not a Lean limit statement.

An author replay (new output objects, existing checksum-pinned base) uses the module order SparseSharp, SparseSharpQuant. The old frozen exact-only source package is unchanged.
