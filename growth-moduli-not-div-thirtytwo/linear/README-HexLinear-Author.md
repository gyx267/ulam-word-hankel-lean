# Linear threshold for every modulus not divisible by 32

AI-authored Lean proof, author clean replay passed against the Hex certified trie closure. For any positive m with 32∤m, q its odd part, there is a threshold L≤187+140(q−1). For each n≥L the literal binary Ulam words of length n have m equally large disjoint lists with no duplicates, one per ordinary residue class, each with at least 1.142^(n−L) elements. This is not a limit for the full language, and says nothing for moduli divisible by 32.

The ambient Hex result has the sufficient bound 187+140q(q−1). LinearSubset and LinearSwitch avoid multiplicative-order padding by selecting q−1 equal-length switching slots of each type, whose geometric coefficients modulo q cover all residues, and retain the same exact finite accepting terminal registry. The final endpoint is UlamGrowth.OddHexLinear.balanced_growth_not_dvd_thirtytwo_linear.

Compile the base Hex trie source archive SHA256 56180456891d2edb29861328d26743ec9f6348250611293baa16d77d5b8e740f. Run replay-hex-linear.sh GROWTH_OBJ MOD6_OBJ ODD_OBJ DOUBLE_OBJ HEX_OBJ with official Lean 4.19.0 and fresh output. The auxiliary source archive contains no object files. Its clean author replay is included. Independent code and mathematics replay must be checked separately.
