import LiteralTwoOne

/-!
The fully numerical parity table for the raw count of cuts, with no equality
exclusion. This is an exact all-argument identity, not a finite computation.
-/
namespace UlamTwoLiteral
open UlamStructure

/-- The count for the previous gap; the negative gap at zero contributes 0. -/
def rawPrev (x y z : Nat) : Nat := (List.range y).countP (rawPred x (y-1) z)

theorem rawPrev_inverse (x y z : Nat) : rawPrev x (y+1) z = rawInner x y z := by
  simp [rawPrev, rawInner]

theorem count_parities (p : Nat→Bool) (n : Nat) :
    (List.range (2*n)).countP p = (List.range n).countP (fun i => p (2*i)) +
      (List.range n).countP (fun i => p (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, List.range_succ, List.range_succ,
      List.countP_append, List.countP_append, List.countP_singleton, List.countP_singleton, ih]
    have h (q : Nat→Bool) :
        (List.range (n+1)).countP q = (List.range n).countP q + (if q n then 1 else 0) := by
      rw [List.range_succ, List.countP_append, List.countP_singleton]
    rw [h, h]
    omega

theorem count_parities_extra_even (p : Nat→Bool) (n : Nat) :
    (List.range (2*n+1)).countP p = (List.range (n+1)).countP (fun i => p (2*i)) +
      (List.range n).countP (fun i => p (2*i+1)) := by
  conv => lhs; rw [List.range_succ, List.countP_append, List.countP_singleton, count_parities]
  conv => rhs; rw [List.range_succ, List.countP_append, List.countP_singleton]
  omega

theorem countP_cond (p : Nat→Bool) (b : Bool) (n : Nat) :
    (List.range n).countP (fun i => b && p i) = if b then (List.range n).countP p else 0 := by
  cases b <;> simp

theorem pred_even_even (x y z i : Nat) (b c : Bool) (hi : i≤y) :
    rawPred (2*x+b.toNat) (2*y) (2*z+c.toNat) (2*i) = rawPred x y z i := by
  unfold rawPred
  rw [show 2*y-2*i=2*(y-i) by omega]
  cases b <;> cases c <;> simp [Bool.toNat, digits00, digits01, digits10]

theorem pred_even_odd (x y z i : Nat) (b c : Bool) (hi : i<y) :
    rawPred (2*x+b.toNat) (2*y) (2*z+c.toNat) (2*i+1) =
      (!(b || c) && rawPred x (y-1) z i) := by
  unfold rawPred
  rw [show 2*y-(2*i+1)=2*(y-1-i)+1 by omega]
  cases b <;> cases c <;> simp [Bool.toNat, digits00, digits01, digits10, digits11]

theorem pred_odd_even (x y z i : Nat) (b c : Bool) (hi : i≤y) :
    rawPred (2*x+b.toNat) (2*y+1) (2*z+c.toNat) (2*i) =
      (!b && rawPred x y z i) := by
  unfold rawPred
  rw [show 2*y+1-2*i=2*(y-i)+1 by omega]
  cases b <;> cases c <;> simp [Bool.toNat, digits00, digits01, digits10, digits11]

theorem pred_odd_odd (x y z i : Nat) (b c : Bool) (hi : i≤y) :
    rawPred (2*x+b.toNat) (2*y+1) (2*z+c.toNat) (2*i+1) =
      (!c && rawPred x y z i) := by
  unfold rawPred
  rw [show 2*y+1-(2*i+1)=2*(y-i) by omega]
  cases b <;> cases c <;> simp [Bool.toNat, digits00, digits01, digits10, digits11]

theorem raw_halve_even (x y z : Nat) (b c : Bool) :
    rawInner (2*x+b.toNat) (2*y) (2*z+c.toNat) =
      rawInner x y z + (if !(b || c) then rawPrev x y z else 0) := by
  unfold rawInner rawPrev
  rw [count_parities_extra_even, ← countP_cond]
  congr 1
  · apply List.countP_congr
    intro i hi
    rw [pred_even_even _ _ _ _ _ _ (by have := List.mem_range.mp hi; omega)]
  · apply List.countP_congr
    intro i hi
    rw [pred_even_odd _ _ _ _ _ _ (List.mem_range.mp hi)]

theorem raw_halve_odd (x y z : Nat) (b c : Bool) :
    rawInner (2*x+b.toNat) (2*y+1) (2*z+c.toNat) =
      (if !b then rawInner x y z else 0) + (if !c then rawInner x y z else 0) := by
  unfold rawInner
  rw [show 2*y+1+1=2*(y+1) by omega, count_parities, ← countP_cond, ← countP_cond]
  congr 1
  · apply List.countP_congr
    intro i hi
    rw [pred_odd_even _ _ _ _ _ _ (by have := List.mem_range.mp hi; omega)]
  · apply List.countP_congr
    intro i hi
    rw [pred_odd_odd _ _ _ _ _ _ (by have := List.mem_range.mp hi; omega)]

theorem rawPrev_halve_even (x y z : Nat) (b c : Bool) :
    rawPrev (2*x+b.toNat) (2*y) (2*z+c.toNat) =
      (if !b then rawPrev x y z else 0) + (if !c then rawPrev x y z else 0) := by
  cases y with
  | zero => simp [rawPrev]
  | succ y =>
    rw [show 2*(y+1)=2*y+1+1 by omega, rawPrev_inverse, raw_halve_odd, rawPrev_inverse]

theorem rawPrev_halve_odd (x y z : Nat) (b c : Bool) :
    rawPrev (2*x+b.toNat) (2*y+1) (2*z+c.toNat) =
      rawInner x y z + (if !(b || c) then rawPrev x y z else 0) := by
  rw [rawPrev_inverse, raw_halve_even]

#print axioms raw_halve_even
#print axioms raw_halve_odd
#print axioms rawPrev_halve_even
#print axioms rawPrev_halve_odd

end UlamTwoLiteral

