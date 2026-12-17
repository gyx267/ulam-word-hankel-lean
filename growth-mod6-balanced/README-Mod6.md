# Equal large witnessed subfamilies modulo 6

For each binary word length n ≥ 155 the endpoint balanced_growth constructs
six pairwise disjoint collision-free lists of equal size N, one in each
numerical residue class modulo 6, with 1142^(n-155) ≤ 1000^(n-155)·N.
Thus every class has this lower bound. This says nothing about the limiting
frequencies of the entire language. It does not solve U3.

The certified return graph preserves a mod-6 potential on the seeded orbit:
the numerical value mod 3 and the parity of the trailing bit give a unique
joint residue mod 6. The seed's numeric residue is 2, as is its potential.
Return walks preserve 2, and both pumping loops preserve this same value.
For each length class mod 4 and each color, a checked terminal suffix produces
that color; lengths can vary by multiples of 4 and are offset by 12/32-bit
loop padding. The four classwise maximum suffix lengths are 16,17,22,23.
A reserve of 116 bits leaves at least 56 bits to pad after the return and
suffix, ensuring its residue is unchanged and its length is exact.
Injection follows from the fixed-length graph walk prefix, and same-word
overlap between distinct colors is ruled out by the numeric residue.

The finite certificate checks 2,138 recursive truth rows in 17 modules.
Python is an optional generator only; the Lean kernel checks every used finite fact.
Run LEAN_BIN=/path/to/official/lean-4.19.0/bin/lean bash replay_balanced6.sh
/path/to/growth, where growth belongs to public Ulam commit
da96e7edfd99cea3d51200440294e48b0acd8f2d. No Mathlib needed.
