import NumericTable
import EdgeTable
namespace UlamGrowth
open UlamWeightedSCC

theorem packedFast_eq : fast = ulam := by
  exact lookupTruth_eq lookupRow truthSize (numCheck_sound numericTableOk) addr

theorem certified_seed : state 13 base = decode (row 0).bits := by
  have h : (row 0).bits = 22327536009 := by decide
  rw [h]
  exact seed_real packedFast_eq

theorem certified_base_safe : Safe 13 base :=
  safe_cutoff_mono (by decide : 11 ≤ 13) (old_safe packedFast_eq)

theorem certified_edge (i j : Nat) (hi : i < size) (b : Bool) (he : (b,j) ∈ (row i).edges) :
    step 13 (decode (row i).bits) b = some (decode (row j).bits) :=
  edge_sound packedFast_eq i j hi b he

theorem certified_pad (a b d : Nat) (hd : d < 4) :
    ∃ s', follow 13 (state 13 base) (actualPad a b d) = some s' ∧ s'.flags[11]! = true :=
  actualPadFastSound packedFast_eq a b d hd

#print axioms packedFast_eq
#print axioms certified_base_safe
#print axioms certified_edge
#print axioms certified_pad
end UlamGrowth

