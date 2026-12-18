# Complete characteristic-two Jordan form **after row reversal**

Let M_k be the 2^k-square alternating single-flip Ulam matrix of CHAR2.md, J the permutation reversing row order, and N=J M_k over F₂. Row reversal is not conjugation: all statements about Jordan blocks below are for N, not M. They give ranks of M as well, since J is invertible. For all k≥1, N is similar over F₂ to 2^(k−1) copies of the 2-by-2 Jordan block with eigenvalue 0 for odd k, 1 for even k. At k=0, N=[1]. Thus N²=0 and image equals kernel for odd k, whereas N²=I for even k. For k≥1 even, N is generally not I and indeed has exactly the stated nontrivial Jordan blocks.

Write H for the coefficient multiplier corresponding to N and λ for its constant. In parity coordinates H−λ=a+X_0 b, where a has constant 0, b has constant 1. This uses only 2^k≡1 or 2 mod 3; h(1)=1 in either case for k≥1. Thus a²=0 and b²=1. The map
T(x,y)=(x+a y, b y)
is linear with inverse T⁻¹(c,d)=(c+a b d,b d). Multiplication by H−λ sends T(x,y) to (a x,b x)=T(0,x), giving the asserted similarity. An immediate useful check: in the odd case the single copy of the shift maps each even-coordinate basis vector onto the corresponding odd-coordinate basis vector and kills the latter; there is neither an extra zero block nor an unspecified finite-rank defect.

AltCharTwoJordan.lean explicitly defines N by the literal Ulam matrix dot products with reversed rows. The names are reflected_mul, frame_add, frame_inverse, odd_reflected_jordan, even_reflected_jordan, even_reflected_involution, base_matrix. Both parity-specific similarities have explicit two-sided inverse identities. Unlike a bare kernel count, the statements provide simultaneous source/target basis changes. They do not prove the original (unreversed) matrix's Jordan form or any positive odd characteristic case. No novelty priority or full-language density is asserted.

Reproduce: LEAN_BIN=/absolute/path/to/lean bash replay-char2-jordan.sh. This scratch-independent 12-source serial build checks official Lean 4.19.0, warnings as errors and standard axioms; see CLEAN-CHAR2-JORDAN.log and SHA256SUMS-CHAR2-JORDAN. It neither fetches dependencies nor uses project oleans.
