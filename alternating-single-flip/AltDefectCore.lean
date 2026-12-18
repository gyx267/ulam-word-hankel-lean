import Digits

/-! Arithmetic part of the single-flip alternating-word criterion.
    row index = word length minus one; integer columns are zero-extended.
    This file on its own does NOT prove the literal Ulam cut-count bridge. -/
namespace AltDefect
open UlamStructure

def pas : Nat → Int → Bool
  | 0, i => decide (i=0)
  | r+1, i => Bool.xor (pas r i) (pas r (i-1))

theorem pas_two (r : Nat) (i : Int) :
    pas (r+2) i = Bool.xor (pas r i) (pas r (i-2)) := by
  change Bool.xor (Bool.xor (pas r i) (pas r (i-1)))
    (Bool.xor (pas r (i-1)) (pas r (i-1-1))) = _
  rw [show i-1-1=i-2 by omega]
  cases pas r i <;> cases pas r (i-1) <;> cases pas r (i-2) <;> rfl

def unique4 (a b c d : Bool) : Bool :=
  a.toNat+b.toNat+c.toNat+d.toNat == 1

private theorem uq₁ (x y : Bool) : unique4 false false x y=Bool.xor x y := by
  cases x <;> cases y <;> rfl
private theorem uq₂ (x y : Bool) : unique4 x y false false=Bool.xor x y := by
  cases x <;> cases y <;> rfl
private theorem uq₃ (u v w : Bool) : unique4 (Bool.xor u v) (Bool.xor v w) u w=false := by
  cases u <;> cases v <;> cases w <;> rfl

def allowed (r : Nat) (i : Int) : Bool := if r%3=1 then false else pas r i

theorem allowed_step (r : Nat) (i : Int) :
    allowed (r+2) i =
    unique4 (allowed (r+1) i) (allowed (r+1) (i-1))
      (allowed r i) (allowed r (i-2)) := by
  rcases (show r%3=0 ∨ r%3=1 ∨ r%3=2 by omega) with h|h|h
  · have h₁ : (r+1)%3=1 := by omega
    have h₂ : (r+2)%3≠1 := by omega
    have h₀ : r%3≠1 := by omega
    simp only [allowed,if_pos h₁,if_neg h₂,if_neg h₀,uq₁,pas_two]
  · have h₁ : (r+1)%3≠1 := by omega
    have h₂ : (r+2)%3≠1 := by omega
    simp only [allowed,if_pos h,if_neg h₁,if_neg h₂,uq₂]
    rfl
  · have h₀ : r%3≠1 := by omega
    have h₁ : (r+1)%3≠1 := by omega
    have h₂ : (r+2)%3=1 := by omega
    simp only [allowed,if_pos h₂,if_neg h₁,if_neg h₀]
    change false = unique4 (Bool.xor (pas r i) (pas r (i-1)))
      (Bool.xor (pas r (i-1)) (pas r (i-1-1))) _ _
    rw [show i-1-1=i-2 by omega,uq₃]

theorem classification_of_four_cut
    (F : Nat → Int → Bool)
    (h₀ : ∀ i, F 0 i = decide (i=0))
    (h₁ : ∀ i, F 1 i = false)
    (hs : ∀ r i, F (r+2) i =
       unique4 (F (r+1) i) (F (r+1) (i-1)) (F r i) (F r (i-2))) :
    ∀ r i, F r i = allowed r i := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i
    cases r with
    | zero => exact h₀ i
    | succ r =>
      cases r with
      | zero => exact h₁ i
      | succ r =>
        rw [hs, allowed_step,ih (r+1) (by omega),ih r (by omega)]
        rw [ih (r+1) (by omega),ih r (by omega)]

theorem pas_outside (r : Nat) (i : Int) (h : i<0 ∨ (r:Int)<i) :
    pas r i=false := by
  induction r generalizing i with
  | zero =>
    have : i≠0 := by omega
    simp [pas,this]
  | succ r ih =>
    rw [pas,ih i (by omega),ih (i-1) (by omega)]
    rfl

theorem pas_left (r : Nat) : pas r 0=true := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pas,ih,pas_outside r (0-1) (by omega)]
    rfl

theorem pas_right (r : Nat) : pas r r=true := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pas,pas_outside r ((r+1:Nat):Int) (by omega), show ((r+1:Nat):Int)-1=r by omega,ih]
    rfl

theorem pas_noCarry (a b : Nat) : pas (a+b) a = noCarry a b := by
  apply criterion_of_pascal (fun i j => pas (i+j) i)
  · intro i
    simpa using pas_right i
  · intro j
    simpa using pas_left j
  · intro i j
    have h : i+1+(j+1)=(i+(j+1))+1 := by omega
    rw [h,pas,show ((i+1:Nat):Int)-1=i by omega,show i+1+j=i+(j+1) by omega]
    exact Bool.xor_comm _ _

theorem noCarry_of_four_cut
    (F : Nat → Int → Bool)
    (h₀ : ∀ i, F 0 i = decide (i=0))
    (h₁ : ∀ i, F 1 i = false)
    (hs : ∀ r i, F (r+2) i =
       unique4 (F (r+1) i) (F (r+1) (i-1)) (F r i) (F r (i-2)))
    (a b : Nat) : F (a+b) a = (if (a+b)%3=1 then false else noCarry a b) := by
  rw [classification_of_four_cut F h₀ h₁ hs,allowed,pas_noCarry]

#print axioms noCarry_of_four_cut
end AltDefect
