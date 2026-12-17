import SparseSharp
namespace UlamTwoLiteral
open SparseMod3Abstract

private theorem twice_square_lower (k : Nat) (hk : 2≤k) :
    two k*two k≤2*(sparseDen (2*cutoff k):Int) := by
  rw [sparseDen_at k hk]
  have hx : (4:Int)≤two k := by
    rw [←cutoff_cast]
    exact_mod_cast width_ge_four k hk
  have h := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤(k:Int)+3 by omega) (show 0≤two k by omega)
  rw [Int.one_mul] at h
  omega

private theorem square_lower (k : Nat) (hk : 2≤k) :
    two (k-1)*two (k-1)≤(sparseDen (2*cutoff k-2):Int) := by
  rw [sparseDen_before k hk]
  have hx : 0≤two (k-1) := by rw [←cutoff_cast]; omega
  have h := Int.mul_nonneg (show 0≤(k:Int)+1 by omega) hx
  omega

theorem sparse_quant_at (k : Nat) (hk : 2≤k) :
    two k*(4*(sparseDen (2*cutoff k):Int)-
      (2*cutoff k:Nat)*(centeredTwo (2*cutoff k):Int))
    ≤ (4*((k:Int)+4))*(sparseDen (2*cutoff k):Int) := by
  rw [sparseDeficit_at k hk]
  have hx : 0≤two k := by rw [←cutoff_cast]; omega
  have hc : 0≤2*((k:Int)+4) := by omega
  have hm := Int.mul_le_mul_of_nonneg_left (twice_square_lower k hk) hc
  rw [Int.mul_sub,Int.mul_left_comm (two k),←Int.mul_assoc]
  rw [←Int.mul_assoc] at hm
  rw [←Int.mul_assoc (2*((k:Int)+4)) 2] at hm
  have he : 2*((k:Int)+4)*2 = 4*((k:Int)+4) := by omega
  rw [he] at hm
  have hp := Int.mul_nonneg hx (show (0:Int)≤4 by decide)
  omega

theorem sparse_quant_before (k : Nat) (hk : 2≤k) :
    two (k-1)*(4*(sparseDen (2*cutoff k-2):Int)-
      (2*cutoff k-2:Nat)*(centeredTwo (2*cutoff k-2):Int))
    ≤ (4*(k:Int)+6)*(sparseDen (2*cutoff k-2):Int) := by
  rw [sparseDeficit_before k hk,
    Int.mul_left_comm (two (k-1)),←Int.mul_assoc]
  rw [Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left (square_lower k hk) (show 0≤4*(k:Int)+6 by omega)

#print axioms sparse_quant_at
#print axioms sparse_quant_before
end UlamTwoLiteral
