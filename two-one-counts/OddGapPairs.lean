import ExceptionalDiagonals

/-! Odd outside-zero sums, and the exact change when the gap is incremented. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure

theorem specialGap_even (y : Nat) (h : specialGap y) : y%2=0 := by
  obtain ⟨k,hk,rfl⟩ := h
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  change (width k-2)%2=0
  omega

theorem odd_outside_no_ends (x y z : Nat) (ho : (x+z)%2=1)
    (hn : ¬ (specialGap y ∧ (x+z=y+1 ∨ x+z=y+3))) :
    ulam (twoWord x y z) = (inner x y z == 1) := by
  apply ulam_at_free_ends _ _ _ (x+z-1) (by omega)
  intro a b hab
  cases h : ulam (twoWord a y b) with
  | false => rfl
  | true =>
    obtain ⟨k,hk,hy,hgeo⟩ := (even_outer_classification a y b (by omega)).mp h
    have hM := width_ge_four k hk
    have hspec : specialGap y := ⟨k,hk,hy⟩
    exfalso
    apply hn
    refine ⟨hspec,?_⟩
    rcases hgeo with ⟨ha,_,_⟩ | ⟨ha,_,_⟩
    · exact .inl (by omega)
    · unfold gap at hy
      exact .inr (by omega)

theorem gap_odd_membership (k x z : Nat) (hk : 2≤k) (ho : (x+z)%2=1) :
    ulam (twoWord x (gap k) z)=true ↔ (width k∣x+z+1) ∧ x+z≠width k-1 := by
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  by_cases h₁ : x+z=width k-1
  · have hf := gap_next k x z hk h₁
    simp [hf,h₁]
  · by_cases h₂ : x+z=width k+1
    · have hf := gap_following k x z hk h₂
      have hn : ¬ width k∣x+z+1 := by
        rw [show x+z+1=width k+2 by omega]
        exact gap_width_not_div_two_more _ hk
      simp [hf,hn]
    · rw [odd_outside_no_ends _ _ _ ho (by unfold gap; omega),
        inner_of_sum_ne _ _ _ (by unfold gap; omega),beq_iff_eq,raw_odd_at_gap _ _ _ hk ho]
      simp [h₁]

theorem even_gap_odd_membership (x y z : Nat) (hy : y%2=0) (ho : (x+z)%2=1) :
    ulam (twoWord x y z)=true ↔ rawInner x y z=1 ∧ ¬ (specialGap y ∧ x+z=y+1) := by
  by_cases hG : specialGap y
  · obtain ⟨k,hk,h⟩ := hG
    change y=gap k at h
    subst y
    have hG : specialGap (gap k) := ⟨k,hk,rfl⟩
    have hM := width_ge_four k hk
    rw [gap_odd_membership _ _ _ hk ho,raw_odd_at_gap _ _ _ hk ho]
    have heq : (x+z=gap k+1) ↔ x+z=width k-1 := by unfold gap; omega
    simp [hG,heq]
  · rw [odd_outside_no_ends _ _ _ ho (by simp [hG]),
        inner_of_sum_ne _ _ _ (by omega),beq_iff_eq]
    simp [hG]

theorem odd_gap_no_ends (x y z : Nat) (hy : y%2=1) (ho : (x+z)%2=1) :
    ulam (twoWord x y z) = (inner x y z == 1) :=
  odd_outside_no_ends _ _ _ ho (fun h => by have := specialGap_even y h.1; omega)

theorem allones_membership (k x z : Nat) (hk : 0<k) (ho : (x+z)%2=1) :
    ulam (twoWord x (width k-1) z)=true ↔ (width k∣x+z+1) ∧ x+z≠width k-1 := by
  have hE := width_even k hk
  have hp : 0<width k := Nat.pow_pos (by decide)
  rw [odd_gap_no_ends _ _ _ (by omega) ho]
  have hpw : rawInner x (width k-1) z=1 ↔ width k ∣ x+z+1 := allones_raw x z k
  by_cases hs : x+z=width k-1
  · have hnc := allones_disjoint x z k hs
    have hC := hpw.mpr (by rw [show x+z+1=width k by omega]; exact Nat.dvd_refl _)
    rw [inner_equals_raw_sub, hC, removed, if_pos ⟨hs,hnc⟩]
    simp [hs]
  · rw [inner_of_sum_ne _ _ _ hs,beq_iff_eq,hpw]
    simp [hs]

theorem raw_gap_inc_even (x y z : Nat) (hy : y%2=0) (ho : (x+z)%2=1) :
    rawInner x (y+1) z = rawInner x y z := by
  rw [show y=2*(y/2) by omega]
  exact raw_gap_increment x z (y/2) ho

def gotExtra (x y z : Nat) : Prop :=
  x+z=y+1 ∧ noCarry x z=true ∧ zeroDigits (y+1)=1

instance (x y z : Nat) : Decidable (gotExtra x y z) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem odd_gap_extra_step (x y z : Nat) (hy : y%2=0) (ho : (x+z)%2=1)
    (hn : ¬(y=0 ∧ x+z=1)) :
    ulam (twoWord x (y+1) z) = (ulam (twoWord x y z) || decide (gotExtra x y z)) := by
  by_cases hs : specialGap y
  · obtain ⟨k,hk,he⟩ := hs
    change y=gap k at he
    subst y
    have hM := width_ge_four k hk
    have hg : gap k+1=width k-1 := by unfold gap; omega
    have hnew := allones_membership k x z (by omega) ho
    have hold := gap_odd_membership k x z hk ho
    have hx : ¬ gotExtra x (gap k) z := by
      unfold gotExtra
      rw [hg]
      change ¬ (x+z=width k-1 ∧ noCarry x z=true ∧ zeroDigits (2^k-1)=1)
      simp [zeroDigits_of_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    rw [hg,Bool.or_eq_true,decide_eq_true_eq,hnew,hold]
    simp [hx]
  · apply Bool.eq_iff_iff.mpr
    have hyo : (y+1)%2=1 := by omega
    rw [odd_gap_no_ends _ _ _ hyo ho,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,
      even_gap_odd_membership _ _ _ hy ho]
    simp only [hs,false_and,not_false_eq_true,and_true]
    rw [inner_equals_raw_sub]
    by_cases hcut : x+z=y+1 ∧ noCarry x z=true
    · have hC := (raw_identical x (y+1) z hcut.1 hcut.2).1
      have hD : zeroDigits (y+1)≠0 := by
        intro hz
        obtain ⟨k,hk⟩ := zeroDigits_zero_decompose (y+1) hz
        by_cases hk' : 2≤k
        · exact hs ⟨k,hk',by omega⟩
        · have hk0 : k=0 ∨ k=1 := by omega
          rcases hk0 with rfl|rfl <;> simp at hk <;> omega
      have hpos : 0<zeroDigits (y+1) := by omega
      have hpow : 2≤2^zeroDigits (y+1) := Nat.pow_le_pow_right (n:=2) (by decide) hpos
      have hold : rawInner x y z≠1 := by
        rw [←raw_gap_inc_even _ _ _ hy ho,hC]
        omega
      unfold removed gotExtra
      rw [if_pos hcut,hC]
      simp only [hold,false_or,hcut.1,hcut.2,true_and]
      constructor
      · intro h
        have hp : 2^zeroDigits (y+1)=2 := by omega
        by_cases ht : zeroDigits (y+1)=1
        · exact ht
        · have hlt := Nat.pow_lt_pow_of_lt (a:=2) (by decide)
            (show 1<zeroDigits (y+1) by omega)
          omega
      · intro h
        rw [h]
    · unfold removed gotExtra
      rw [if_neg hcut,Nat.sub_zero,raw_gap_inc_even _ _ _ hy ho]
      have hG : ¬ (x+z=y+1 ∧ noCarry x z=true ∧ zeroDigits (y+1)=1) :=
        fun hh => hcut ⟨hh.1,hh.2.1⟩
      simp [hG]

theorem gotExtra_not_old (x y z : Nat) (hy : y%2=0) (ho : (x+z)%2=1)
    (h : gotExtra x y z) : ulam (twoWord x y z)=false := by
  rw [Bool.eq_false_iff]
  intro hu
  have hC := (raw_identical x (y+1) z h.1 h.2.1).1
  rw [h.2.2] at hC
  have hp := raw_gap_inc_even x y z hy ho
  have hold := ((even_gap_odd_membership x y z hy ho).mp hu).1
  omega

#print axioms even_gap_odd_membership
#print axioms odd_gap_extra_step
#print axioms gotExtra_not_old

end UlamTwoLiteral

