# Exact ordinary 64-bit Markov-type census and a directional identity

**AI-generated mathematics and Lean 4.19.0 formalization**, independently
rebuilt from 75 source modules. This finite census concerns *all ordinary
64-bit binary words*, not just Ulam words; it does not prove modular
equidistribution of the Ulam language.

Partition the ordinary words by first bit, last bit, number of digits
different from the first, and number of adjacent changes. These determine the
usual first-order type (directed bigram counts). For a fixed type, let
(a,b,c) be the counts of ordinary numeric residues 0, 1, 2 modulo 3.

The Lean theorem `all_literal_64_census_and_sharp` proves a complete literal
census, including:

- Total mass 2^64 and exactly 4,034 nonempty types.
- Exactly 2,052 **words** belong to types for which the residue never changes.
- For every nonempty type whose residue is not constant, the squared modulus
  of the mean cube-root character is at most 7/16. The sharp witness has
  counts (0,90,30).

Lean proves the equivalent integer inequality

    16(a²+b²+c²) ≤ 7(a+b+c)² + 16(ab+bc+ca)

or the frozen alternative. The ordinary complex-number interpretation is a
mathematical corollary of the integer statement, not a separate complex
analysis formalization. The independent run-parity/partition counting
algorithm reproduces every one of the 12,102 residue counts.

The archive also verifies `symmetric_directional_flux`, an exact finite
identity for symmetric weights: contributions between accepted vertices
cancel, leaving an oriented signed exit-weight difference. It does not
assert that this difference vanishes for Ulam words.

## Reproduce

[Full verified source archive](Markov64-Lean419-verified-source.tar.gz) contains
all 75 Lean sources, local replay script, arithmetic checks and author logs.
The distributed source archive is the author's frozen archive with the
unformalized research notes removed and the manifest regenerated; all
mathematical source files and the replay script remain byte-identical to the
independently audited versions. No compiled objects are included.

```sh
tar xzf Markov64-Lean419-verified-source.tar.gz
cd directional-source-package
LEAN_BIN=/absolute/path/to/lean bash replay.sh
```

Official Lean 4.19.0 (commit 6caaee842e94), no Mathlib. The complete clean
replay needs Python 3 for additional integer checks, which are not Lean proof
oracles. The Lean top theorem uses only standard axioms propext,
Classical.choice, Quot.sound. The `statements/` files are readable excerpts;
rebuild from the full archive.

Independent evidence: [audit verdict](audit/VERIFIED.md), [clean replay](audit/independent.log)
and [separate numerical algorithm](audit/runs.py). No claim of first discovery
or a solved Ulam asymptotic problem.
