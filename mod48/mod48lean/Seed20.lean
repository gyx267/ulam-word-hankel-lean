import ModularRecursion
namespace Ulam48.Seed20
open ModularRecursion
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def fromBits (s : String) : List Bool := s.toList.map (· == '1')
def value (w : List Bool) : Nat :=
  w.foldl (fun a b => 2*a + if b then 1 else 0) 0
def word : List Bool := fromBits "1010110010110100110010"
def rows : Array Nat := #[4771014,6,86,46,362,14,90,6,22,14,1370,6,342,174,426,46,106,14,26,6,6,2]
theorem rows_0 : (List.range' 0 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_3 : (List.range' 3 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_6 : (List.range' 6 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_9 : (List.range' 9 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_12 : (List.range' 12 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_15 : (List.range' 15 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_18 : (List.range' 18 3).all (oneCheckedRow word rows) = true := by decide +kernel
theorem rows_21 : (List.range' 21 1).all (oneCheckedRow word rows) = true := by decide +kernel

theorem all_rows : allCheckedRows word rows = true := by
  unfold allCheckedRows
  rw [show List.range word.length = (List.range' 0 3) ++ (List.range' 3 3) ++ (List.range' 6 3) ++ (List.range' 9 3) ++ (List.range' 12 3) ++ (List.range' 15 3) ++ (List.range' 18 3) ++ (List.range' 21 1) by decide +kernel]
  simp only [List.all_append, rows_0, rows_3, rows_6, rows_9, rows_12, rows_15, rows_18, rows_21, Bool.and_self]
theorem literal_member : recAt word word.length 0 word.length = true := by
  rw [← checked_sound word rows all_rows 0 word.length (by simp) (by decide +kernel)]
  decide +kernel
theorem literal_safe_tail : Safe word := by
  intro i len hi hl hu hw
  exact checked_tail_sound word rows all_rows (by decide +kernel) hi hl hu hw

theorem seed_labels : word.length % 4 = 2 ∧ value word % 3 = 0 ∧ word.length ≤ 38 := by decide +kernel
theorem exact_state : memoryState word = (fromBits "0110010110100110010", [true, false, false, true, false, false, false, true, true, false]) := by
  rw [← table_state_sound word rows all_rows (by decide +kernel)]
  decide +kernel
#print axioms exact_state
#print axioms seed_labels

#print axioms literal_member
#print axioms literal_safe_tail
end Ulam48.Seed20
