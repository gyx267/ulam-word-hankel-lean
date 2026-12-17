# Exact mod-3 counts in the sparse Ulam layer

AI-generated and independently replayed with Lean 4.19.0, Std only. For n ≥ 5,
this is the complete layer of words containing exactly one or two copies of
either digit. Let S and T be the counts with one and two ones, and let E count
the two-one words in a particular center residue (0 for even n, 2 for odd n).
In centered residue order, the exact counts are (2E, S+T−E, S+T−E). The
center fraction is at most 4/n; this describes only the sparse layer and
does not disprove or prove full-language equidistribution.

[Exact statement and Lean endpoints](README.md) · [Proof notes](proof-note.md) ·
[Independent replay log](independent-replay.log).
The independent log SHA-256 is
`0d14da3fc28de65c8999e6eaf09562ecdbc911388df4b0587f98eae459c8a949`.
All 26 modules were independently rebuilt from source; the endpoints use only
the three standard Lean axioms (propositional extensionality, choice, and
quotient soundness). The displayed real-limit consequences are mathematical
corollaries, not checked real-analysis theorems in Lean.

Run `bash sparse-mod3/replay-from-repo.sh` at the repository root; it stages
the byte-identical 21 prerequisite sources from `two-one-counts/` together
with the five new modules and checks the original manifest.

### Sharpness

The factor 4 in the sparse center bound is sharp. The two exact formulas and
explicit integer error bounds are independently checked in the two [sharpness
modules](sharp/README.md). Along two dyadic sequences, n times the center
fraction tends to 4. The limit is a paper consequence, not a Lean limit theorem.
[Independent 28-module replay](sharp/independent-replay.log).

Run `bash sparse-mod3/replay-from-repo.sh --sharp` to also build the two
supplementary modules after verifying both manifests.
