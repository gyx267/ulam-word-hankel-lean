import SparseBias

/-! The same exact finite counts in the ordinary, uncentered labels 0,1,2. -/
namespace UlamTwoLiteral
open UlamGrowth

def ordinaryCount (l : List Word) (a : Nat) : Nat :=
  l.countP (fun w => decide (bitsVal w%3=a))

theorem ordinary_sparse_of_label (n a : Nat) (hn : 5≤n) (ha : a<3) :
    ordinaryCount (literalSparse n) a =
    classCount (literalSparse n) ((a+3-center n)%3) := by
  unfold ordinaryCount classCount
  apply List.countP_congr
  intro w hw
  have hlen := ((literalSparse_spec n hn).2 w |>.mp hw).1
  simp only [decide_eq_true_eq,code,hlen]
  unfold center
  by_cases hp : n%2=0 <;> simp only [hp,if_true,if_false] <;> omega

theorem ordinary_sparse_three (n : Nat) (hn : 5≤n) :
    let A := literalSparse n
    let C := 2*centeredTwo n
    let B := 2^bitOnes (n-1)+literalCount n-centeredTwo n
    (ordinaryCount A 0,ordinaryCount A 1,ordinaryCount A 2) =
      if n%2=0 then (C,B,B) else (B,B,C) := by
  dsimp only
  rw [ordinary_sparse_of_label _ 0 hn (by decide),
    ordinary_sparse_of_label _ 1 hn (by decide),ordinary_sparse_of_label _ 2 hn (by decide)]
  obtain ⟨h₀,h₁,h₂⟩ := sparse_three_exact n hn
  by_cases hp : n%2=0 <;> simp [center,hp,h₀,h₁,h₂]

#print axioms ordinary_sparse_three

end UlamTwoLiteral

