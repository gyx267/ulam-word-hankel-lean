import Std
namespace UlamPadding
theorem three_eight (q : Nat) (hq : 14 ≤ q) : ∃ a b : Nat, q = 3*a+8*b := by
  have hm : q % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases h0 : q % 3 = 0
  · exact ⟨q / 3, 0, by omega⟩
  · by_cases h1 : q % 3 = 1
    · exact ⟨(q-16)/3, 2, by omega⟩
    · exact ⟨(q-8)/3, 1, by omega⟩
def tailLength (d : Nat) : Nat :=
  match d with | 0 => 0 | 1 => 1 | 2 => 14 | _ => 11
theorem bounds (d : Nat) (hd : d < 4) :
    tailLength d ≤ 14 ∧ tailLength d % 4 = d := by
  have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases hh with h|h|h|h <;> subst d <;> decide
theorem fill (m : Nat) (hm : 70 ≤ m) :
    ∃ a b : Nat, m = 12*a+32*b+tailLength (m%4) := by
  have hh := bounds (m%4) (Nat.mod_lt _ (by decide))
  obtain ⟨a,b,hab⟩ := three_eight ((m-tailLength (m%4))/4) (by omega)
  exact ⟨a,b,by omega⟩
theorem remove_weight (t a : Nat)
    (h : 1142^(t+6) * 49872505 ≤ 1000^(t+6) * 100000000 * a) :
    1142^t ≤ 1000^t * a := by
  have c : 1000^6 * 100000000 ≤ 1142^6 * 49872505 := by decide
  apply Nat.le_of_mul_le_mul_left (c := 1000^6 * 100000000) _ (by decide)
  calc
    (1000^6 * 100000000) * 1142^t ≤ (1142^6 * 49872505) * 1142^t :=
      Nat.mul_le_mul_right _ c
    _ = 1142^(t+6) * 49872505 := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 1000^(t+6) * 100000000 * a := h
    _ = (1000^6 * 100000000) * (1000^t * a) := by rw [Nat.pow_add]; ac_rfl
#print axioms fill
#print axioms remove_weight
end UlamPadding
