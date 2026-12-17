# A balanced exponentially large subfamily of binary Ulam words modulo 3

This extends the certified 638-state growth graph from public Ulam repository
revision da96e7edfd99cea3d51200440294e48b0acd8f2d. It does not restate or change
the original count theorem. The new balanced_growth statement, for every
n ≥ 153, constructs three pairwise disjoint collision-free lists of a common
size N, one list in each numerical residue class modulo 3, with
1142^(n−153) ≤ 1000^(n−153)·N. This is not a claim concerning equidistribution
of the entire language, nor a claim to solve U3.

The graph itself does not make the original counted family uniform. Every
transition i --b--> j satisfies phi(j) = (2 phi(i) + b) mod 3, with phi(0)=2.
The affine residue offset is multiplied by 2, equivalently negated modulo 3,
on each edge; the old base residue equals phi(0). Returning to root and
padding with the original even-length loops preserves 2, and the four original
terminal suffixes yield only residues 2, 2, 2, and 0. The positive result uses
new accepting terminal suffixes: for each of four possible length classes
there are three equal-length suffixes, one per residue, with lengths 12,13,18,19.
A reserve of 114 bits, instead of 110, accommodates the return, these terminal
suffixes and the 12/32 padding coins. For each color each word retains its
fixed-length graph prefix, so the arbitrary chosen delays cannot cause
collisions. Between colors disjointness follows from the certified residue.

Source certificate: 1,655 suffix truth rows are checked against the same
literal distinct-cut recursion, with exact Lean kernel computation, across
13 modules. Python is merely the optional finite data generator. Toolchain:
official Lean 4.19.0 (6caaee842e94), core/Std only.

Replay: LEAN_BIN=/absolute/path/to/lean bash replay_balanced.sh /path/to/pinned/repo/growth
