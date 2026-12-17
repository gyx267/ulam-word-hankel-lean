import SparseBias

/-! Exact deficits at the two exceptional subsequences for the sparse
center-class upper bound; in particular the constant 4 is asymptotically sharp. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure SparseMod3Abstract

theorem disjointSplit_at_cutoff (k : Nat) : disjointSplit (cutoff k-1)=cutoff k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cutoff_next]
    have p := cutoff_pos k
    rw [show 2*cutoff k-1=2*(cutoff k-1)+1 by omega,split_odd,ih]

def sparseDen (n : Nat) : Nat := disjointSplit (n-1) + literalCount n

theorem sparseDen_at (k : Nat) (hk : 2≤k) :
    2*(sparseDen (2*cutoff k):Int) =
    two k*two k+((k:Int)+3)*two k-2 := by
  have pp := cutoff_pos k
  have hs : disjointSplit (2*cutoff k-1)=2*cutoff k := by
    rw [←cutoff_next,disjointSplit_at_cutoff]
  unfold sparseDen
  rw [hs,Int.ofNat_add,Int.ofNat_mul,cutoff_cast]
  have ht := exact_literal_at_dyadic k hk
  rw [Int.add_mul,Int.sub_mul] at *
  omega

theorem sparseDen_before (k : Nat) (hk : 2≤k) :
    (sparseDen (2*cutoff k-2):Int) =
    two (k-1)*two (k-1)+((k:Int)+1)*two (k-1) := by
  have p := cutoff_pos (k-1)
  have e : cutoff k=2*cutoff (k-1) := width_step k (by omega)
  have hs : disjointSplit ((2*cutoff k-2)-1)=2*cutoff (k-1) := by
    rw [e,show (2*(2*cutoff (k-1))-2)-1=2*(2*(cutoff (k-1)-1))+1 by omega,
      split_odd,split_even,disjointSplit_at_cutoff]
  unfold sparseDen
  rw [hs,Int.ofNat_add,Int.ofNat_mul,cutoff_cast,exact_literal_before_dyadic k hk]
  rw [Int.add_mul,Int.sub_mul]
  omega

theorem sparseDeficit_at (k : Nat) (hk : 2≤k) :
    4*(sparseDen (2*cutoff k):Int)-
      (2*cutoff k:Nat)*(centeredTwo (2*cutoff k):Int)
    = 2*((k:Int)+4)*two k-4 := by
  have pp := cutoff_pos k
  have hd := sparseDen_at k hk
  have hc : (centeredTwo (2*cutoff k):Int)=two k-1 := centeredTwo_at_width k hk
  rw [hc,Int.ofNat_mul,cutoff_cast]
  generalize hX : two k = X at *
  change 4*(sparseDen (2*cutoff k):Int) - (2*X)*(X-1) = 2*((k:Int)+4)*X-4
  rw [Int.mul_sub,Int.mul_one,Int.mul_assoc,Int.mul_assoc]
  simp only [Int.add_mul,Int.mul_add] at hd ⊢
  omega

theorem sparseDeficit_before (k : Nat) (hk : 2≤k) :
    4*(sparseDen (2*cutoff k-2):Int)-
      (2*cutoff k-2:Nat)*(centeredTwo (2*cutoff k-2):Int)
    = (4*(k:Int)+6)*two (k-1) := by
  have pp := cutoff_pos k
  have hd := sparseDen_before k hk
  have e : cutoff k=2*cutoff (k-1) := width_step k (by omega)
  have hcast : (cutoff k:Int)=2*two (k-1) := by rw [e,Int.ofNat_mul,cutoff_cast]; rfl
  have hc : (centeredTwo (2*cutoff k-2):Int)=two (k-1) := centeredTwo_before_width k hk
  rw [hc,Int.ofNat_sub (by omega : 2≤2*cutoff k),Int.ofNat_mul,hcast,hd]
  generalize hX : two (k-1) = X
  change 4*(X*X+((k:Int)+1)*X)-(2*(2*X)-2)*X=(4*(k:Int)+6)*X
  simp only [←Int.mul_assoc (2:Int) 2 X]
  change 4*(X*X+((k:Int)+1)*X)-(4*X-2)*X=(4*(k:Int)+6)*X
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.one_mul]
  omega

#print axioms sparseDeficit_at
#print axioms sparseDeficit_before
end UlamTwoLiteral
