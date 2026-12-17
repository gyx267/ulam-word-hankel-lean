import Std

namespace UlamStructure

def noCarry (x y : Nat) : Bool := (x &&& y) == 0

theorem noCarry_digits (a b : Nat) (r s : Bool) :
    noCarry (2*a+r.toNat) (2*b+s.toNat) =
    (!(r && s) && noCarry a b) := by
  have h : (2*a+r.toNat) &&& (2*b+s.toNat) =
      2*(a &&& b)+(r && s).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_to_div_mod]
      cases r <;> cases s <;> simp <;> omega
    | succ j =>
      rw [Nat.testBit_and]
      have f (x : Nat) (c : Bool) :
          Nat.testBit (2*x+c.toNat) (j+1) = x.testBit j := by
        rw [← Nat.testBit_div_two]
        congr 1
        cases c <;> simp <;> omega
      rw [f a r, f b s, f (a &&& b) (r && s), Nat.testBit_and]
  unfold noCarry
  rw [h]
  cases r <;> cases s
  all_goals
    first
    | change (2*(a &&& b) == 0) = (a &&& b == 0)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    | change (2*(a &&& b)+1 == 0) = false
      have hn : 2*(a &&& b)+1 ≠ 0 := by omega
      simp [hn]
theorem digits00 (a b : Nat) : noCarry (2*a) (2*b) = noCarry a b := by
  simpa using noCarry_digits a b false false
theorem digits01 (a b : Nat) : noCarry (2*a) (2*b+1) = noCarry a b := by
  simpa using noCarry_digits a b false true
theorem digits10 (a b : Nat) : noCarry (2*a+1) (2*b) = noCarry a b := by
  simpa using noCarry_digits a b true false
theorem digits11 (a b : Nat) : noCarry (2*a+1) (2*b+1) = false := by
  simpa using noCarry_digits a b true true

theorem noCarry_pascal (a b : Nat) :
    noCarry (a+1) (b+1) = Bool.xor (noCarry a (b+1)) (noCarry (a+1) b) := by
  let p := a/2
  let q := b/2
  rcases (show a = 2*p ∨ a = 2*p+1 by dsimp [p]; omega) with ha | ha <;>
  rcases (show b = 2*q ∨ b = 2*q+1 by dsimp [q]; omega) with hb | hb <;>
  rw [ha, hb]
  · simp [digits11, digits01, digits10]
  · rw [show 2*q+1+1 = 2*(q+1) by omega]
    simp [digits10, digits00, digits11]
  · rw [show 2*p+1+1 = 2*(p+1) by omega]
    simp [digits01, digits00, digits11]
  · rw [show 2*p+1+1 = 2*(p+1) by omega, show 2*q+1+1 = 2*(q+1) by omega,
         digits00, digits10, digits01]
    exact noCarry_pascal p q
termination_by a+b
decreasing_by
  dsimp [p,q] at *
  omega

theorem criterion_of_pascal (f : Nat → Nat → Bool)
    (h₀ : ∀ a, f a 0 = true) (h₁ : ∀ b, f 0 b = true)
    (hp : ∀ a b, f (a+1) (b+1) = Bool.xor (f a (b+1)) (f (a+1) b))
    (a b : Nat) : f a b = noCarry a b := by
  cases a with
  | zero => simp [h₁, noCarry]
  | succ a =>
    cases b with
    | zero => simp [h₀, noCarry]
    | succ b =>
      rw [hp, noCarry_pascal, criterion_of_pascal f h₀ h₁ hp a (b+1),
          criterion_of_pascal f h₀ h₁ hp (a+1) b]
termination_by a+b
decreasing_by all_goals omega

#print axioms noCarry_pascal
#print axioms criterion_of_pascal
end UlamStructure


