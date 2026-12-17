# Binary Ulam words with at most two copies of the rarer letter: exact mod-3 counts

AI-generated formalization and mathematical proof notes. This is private
reproducibility material, not a publication or priority claim. All Lean
theorems here refer to the literal ordered-cut definition of binary Ulam
words. The result is about one sparse subfamily, not the entire Ulam language.

## Statement

For \(n\ge5\), let \(A_n\) be the length-\(n\) Ulam words with one or two
ones or one or two zeros. The hypotheses ensure that these four weight
classes are disjoint. Put

* \(S_n=2^{\operatorname{popcount}(n-1)}\): the number with one one.
* \(T_n\): the number with two ones; this is the all-length literal
  counting sequence certified in CompletedLiteralBridge.lean.
* \(E_n\): the number with two ones whose ordinary binary value belongs
  to the class \(c_n\pmod3\), where \(c_n=0\) for even \(n\) and \(c_n=2\)
  for odd \(n\).

The exact values of \(E_n\) are \(M-1\) for \(n=2M\), \(M/2\) for
\(n=2M-2\), \(M=2^k\), \(k\ge2\), and zero at all other lengths.
No one-one Ulam word belongs to the center class.

The counts of \(A_n\) in the centered classes \(0,1,2\) (ordinary value
minus \(c_n\)) are \((2E_n,S_n+T_n-E_n,S_n+T_n-E_n)\). In ordinary
residue order this is the same triple for even \(n\); for odd \(n\)
the center \(2E_n\) moves to class 2. The integer centered Fourier
coefficient, interpreted as the count in class 0 minus the count in
class 1, is \(3E_n-S_n-T_n<0\). In addition, the integer inequality
\[
n\cdot \#\{w\in A_n:V(w)\equiv c_n\bmod3\}\le4\,\# A_n
\]
holds for every \(n\ge5\). Consequently, for the sparse family alone the
normalized centered counts approach \((0,1/2,1/2)\). The mathematical
note proves this is a negligible layer of the full language; it does
not yield a proof or a counterexample for the full-language conjecture.

## Main Lean theorems

* CenterResidues.lean: `two_center_iff`, `one_never_center`,
  `centeredTwo_at_width`, `centeredTwo_before_width`,
  `centeredTwo_other_lengths`.
* ComplementResidues.lean: `ulam_compl`, `compl_code_iff`.
* SparseResidueCounts.lean: `literalSparse_spec`, `sparse_three_exact`,
  `sparse_coefficient_exact`; the first guarantees the intended members,
  with no repetition.
* SparseBias.lean: `sparse_coefficient_negative`,
  `sparse_finite_fraction_bound`.
* OrdinaryResidues.lean: `ordinary_sparse_three`.

The 21 original counting modules are unchanged from the verified
literal counting archive (SHA-256
5dfd7d7e876b06ef55fac061123ccf66d1ee3c2a9cbc33ad005637fd2560d201).
The five modules above are additive. See proof-note.md for the
mathematical derivation, comparisons with [Mandelshtam](https://arxiv.org/pdf/2211.14229#page=3),
and the distinction from [Adutwum et al.'s conjecture](https://arxiv.org/html/2410.01217v2#S6).
The real-limit statement is a straightforward consequence of the
finite bound; no real-limit formalization is claimed in this archive.

## Replay

    sha256sum -c SHA256SUMS
    LEAN=/absolute/path/to/lean bash replay.sh

Requires Bash and Lean 4.19.0 (commit
6caaee842e9495688c1567e78c0e68dbb96942aa) with only bundled Std.
The script builds every module in a fresh local directory, checks proof
sources for unchecked markers, and prints principal axiom dependencies.
Only the standard Lean axioms propext, Classical.choice and Quot.sound
are used. See replay.log.

