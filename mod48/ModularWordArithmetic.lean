
import ModularRecursion

namespace ModularWordArithmetic
open ModularRecursion

def bin : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) * 2^bs.length + bin bs

theorem bin_append (u v : List Bool) :
    bin (u++v) = bin u * 2^v.length + bin v := by
  induction u with
  | nil => simp [bin]
  | cons b u ih =>
    simp only [List.cons_append, bin, List.length_append, Nat.pow_add, ih,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

def flip (w : List Bool) : List Bool := w.map (fun b=>!b)

theorem flip_involution (w : List Bool) : flip (flip w) = w := by
  simp [flip, List.map_map, Function.comp_def]

theorem flip_beq (u v : List Bool) : (flip u == flip v) = (u == v) := by
  by_cases he : u=v
  · simp [he]
  · have hn : flip u ≠ flip v := by
      intro h
      have h' := congrArg flip h
      rw [flip_involution, flip_involution] at h'
      exact he h'
    rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr he]

theorem sub_flip (w : List Bool) (i k : Nat) :
    substring (flip w) i k = flip (substring w i k) := by
  simp [substring,flip,List.map_drop,List.map_take]

theorem nonIdentical_flip (w : List Bool) (i k l : Nat) :
    nonIdentical (flip w) i k l = nonIdentical w i k l := by
  simp [nonIdentical, sub_flip, flip_beq]

theorem rec_flip (w : List Bool) (fuel i len : Nat) :
    recAt (flip w) fuel i len = recAt w fuel i len := by
  induction fuel generalizing i len with
  | zero => rfl
  | succ fuel ih =>
    by_cases he : len = 1
    · simp [recAt,he]
    · simp only [recAt,if_neg he]
      apply congrArg (fun a : Nat => a == 1)
      apply foldl_equiv
      intro t ht a
      simp only [ih,nonIdentical_flip]

theorem complement_value (w : List Bool) :
    bin (flip w) + bin w + 1 = 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;>
      simp only [flip, List.map_cons, List.length_map, List.length_cons, bin,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false, Nat.zero_mul, Nat.one_mul,
        Nat.zero_add, Nat.pow_succ] at * <;> omega

theorem pow_even_mod3 (s : Nat) : 2^(2*s) % 3 = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 2*(s+1)=2*s+2 by omega, Nat.pow_add, Nat.mul_mod, ih]

theorem pow_odd_mod3 (s : Nat) : 2^(2*s+1) % 3 = 2 := by
  rw [Nat.pow_add, Nat.mul_mod, pow_even_mod3]

#print axioms bin_append
#print axioms rec_flip
#print axioms complement_value
#print axioms pow_even_mod3
#print axioms pow_odd_mod3
end ModularWordArithmetic

