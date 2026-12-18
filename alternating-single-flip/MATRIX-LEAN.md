# What is now formalized for the alternating-flip Hankel matrix
The eight-source serial replay `LEAN_BIN=/absolute/path/to/lean bash replay-matrix.sh` uses only official Lean 4.19.0 and a fresh temporary directory. See CLEAN-MATRIX.log.

The word defining entry M[a,b] has a letters to the left of the defect and b letters to its right. Choosing start parity a makes the central background letter 0 before its single flip, so the left/right contexts have a fixed middle seam. The Lean integer action is the ordinary row dot product over all 2^k columns; it is not merely a polynomial-model surrogate.

- `AltDefect.Matrix.rev_entry`: after reversing the row coordinate, an entry (i,b) is true exactly when every set bit of b is also set in i and the literal length satisfies the mod-3 veto. This is the triangular support criterion for every width.
- `AltDefect.Matrix.even_integral_bijective`: for k=2d and every integer target vector, a solution to the ORIGINAL matrix equation exists and is unique on the entire box of 2^k coordinates. The proof actually constructs the solution by row-reversal and forward substitution. The Lean statement uses natural-indexed functions truncated to the box, making no extraneous claim about coordinates outside it. Consequently the matrix is unimodular (rank 2^k); the positive determinant sign is not directly formalized.
- `AltDefect.Matrix.odd_kernel_witness`: for k=2d+1 the literal integer matrix has a nonzero kernel vector, explicitly the elementary vector supported in its last column. The result proves singularity; it does NOT claim that the kernel has dimension one or prove the exact odd ranks/diagonal forms in separate mathematical research notes.

AI-generated proof, independently replayed by a separate AI verifier. The signed threshold/equidistribution results are unrelated; these matrix theorems do not solve the full Ulam distribution.
