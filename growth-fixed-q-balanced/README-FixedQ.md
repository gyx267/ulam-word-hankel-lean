# Balanced Ulam subfamilies: moduli 5, 7, 9

This is an AI-authored formal development building on the existing pinned binary-Ulam-word growth automaton and the mod-6 accepted-tail certificates. It does not make any claim about the asymptotic distribution of the whole language or about arbitrary moduli.

The growth argument takes the entire set of labeled walks of length t+6, where t=n-L. Every walk gets a certified return to the root, a pair of repeatable filler blocks, equal-length switching slots, and an accepting tail. The endpoint remembers the **literal first t+6 walk bits** and thus admits no colliding words within a color. Distinct numeric residues give disjoint lists. Every full residue class count is at least the common witness count, whose exponential lower bound is stated with exact integers as 1142^t ≤ 1000^t N.

| modulus | 96-bit switch slots | offset (L) |
|:--|--:|--:|
| 5 | 4 | 539 |
| 7 | 6 | 731 |
| 9 | 2 | 347 |

A 96-bit slot is either (A^8) or (B^3), where (A,B) are 12-bit and 32-bit already certified root loops. Their affine multipliers modulo 5, 7, and 9 are all one. The differences of the translation terms are respectively 1, 4, and 6. Four or six switch slots span the whole ring for the first two. Two slots span an entire mod-3 coset modulo 9. The lifted mod-6 invariant already forces the returning prefix plus filler to have residue 2 mod 3; the older accepting tails, selected by target modulo 3, supply the three cosets. This uses a certified joint prefix invariant, not inference from CRT marginals.

- `FixedQSwitch.lean`: axiom-free finite witnesses for all residue choices and all four tail length classes.
- `FixedQCertificates.lean`: replayable soundness, true-root accepting tails, and root-loop facts.
- `FixedQCore.lean`: numerical semantics, common reserve, certificates and generic conditional switch-to-balanced-growth theorem.
- `FixedQFinal.lean`: three specific unconditional theorem declarations using the pinned existing certificates.

To reproduce, first build exact growth sources at commit `da96e7edfd99cea3d51200440294e48b0acd8f2d` and the frozen balanced mod-6 sources (archive SHA-256 `c1493b34efe3e1bb10acdb2a963503f209f450256529deb485965e53abf222a9`) with official Lean 4.19.0, then set LEAN_PATH to those outputs plus a directory for the new object files, and compile these four modules in the order above with `-DwarningAsError=true`.
