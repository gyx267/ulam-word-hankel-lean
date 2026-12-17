import RawNeighbor

/-! Outside-even diagonal induction and the all-ones gap identities. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure

def diagonalFalse (y s : Nat) : Prop := ∀ x z, x+z=s → ulam (twoWord x y z) = false

def specialGap (y : Nat) : Prop := ∃ k, 2≤k ∧ y=2^k-2

theorem removed_case (x y z : Nat) (h : removed x y z=1) :
    x+z=y ∧ noCarry x z=true := by
  unfold removed at h
  split at h
  · assumption
  · omega

theorem ulam_false_of_multiple_inner (x y z : Nat) (h : 2≤inner x y z) :
    ulam (twoWord x y z) = false := by
  rw [literal_two_one_recursion]
  simp [show left x y z+inner x y z+right x y z≠1 by omega]

theorem adjacent_rule (x z : Nat) :
    ulam (twoWord x 0 z) = decide ((x+z)%2=1) := by
  by_cases h₀ : x+z=0
  · have hx : x=0 := by omega
    have hz : z=0 := by omega
    subst x
    subst z
    rw [literal_two_one_raw_recursion]
    decide
  · have hi : inner x 0 z=1 := by
      rw [inner_equals_raw_sub]
      simp [rawInner,rawPred,List.range_succ,noCarry_zero_left,noCarry_zero_right,removed,h₀]
    have hl : left x 0 z = if x=0 then 0 else asNat (decide ((x-1+z)%2=1)) := by
      unfold left
      split
      · rfl
      · rw [adjacent_rule (x-1) z]
    have hr : right x 0 z = if z=0 then 0 else asNat (decide ((x+(z-1))%2=1)) := by
      unfold right
      split
      · rfl
      · rw [adjacent_rule x (z-1)]
    rw [literal_two_one_recursion,hl,hr,hi]
    by_cases hs : (x+z)%2=1 <;> by_cases hx : x=0 <;> by_cases hz : z=0 <;>
      by_cases hxl : (x-1+z)%2=1 <;> by_cases hzr : (x+(z-1))%2=1 <;>
      (first | (exfalso; omega) | simp_all [asNat])
termination_by x+z
decreasing_by all_goals omega

theorem zero_outer_rejected (y : Nat) : ulam (twoWord 0 y 0) = false := by
  by_cases hy : y=0
  · subst y
    simp [adjacent_rule]
  · have hraw : rawInner 0 y 0 = y+1 := by
      have hcount : (List.range (y+1)).countP (rawPred 0 y 0) = (List.range (y+1)).length := by
        apply List.countP_eq_length.mpr
        intro i _
        simp [rawPred,noCarry_zero_left,noCarry_zero_right]
      simpa only [rawInner,List.length_range] using hcount
    have hin : inner 0 y 0=y+1 := by rw [inner_equals_raw_sub,hraw]; simp [removed,Ne.symm hy]
    exact ulam_false_of_multiple_inner _ _ _ (by omega)

theorem ulam_at_free_ends (x y z s : Nat) (hs : x+z=s+1) (h : diagonalFalse y s) :
    ulam (twoWord x y z) = (inner x y z == 1) := by
  have hl : left x y z=0 := by
    by_cases hx : x=0
    · simp [left,hx]
    · simp [left,hx,h (x-1) z (by omega),asNat]
  have hr : right x y z=0 := by
    by_cases hz : z=0
    · simp [right,hz]
    · simp [right,hz,h x (z-1) (by omega),asNat]
  rw [literal_two_one_recursion,hl,hr,Nat.zero_add,Nat.add_zero]

theorem even_diagonal_step (x y z : Nat) (hy : 0<y) (hev : (x+z)%2=0) (hs : 2≤x+z)
    (hprev : diagonalFalse y (x+z-2))
    (hnot : ¬ (removed x y z=1 ∧ specialGap y)) :
    ulam (twoWord x y z) = false := by
  by_cases hrem : removed x y z=1
  · have ⟨hy',hnc⟩ := removed_case _ _ _ hrem
    have hye : y%2=0 := by omega
    have hm := (raw_identical _ _ _ hy' hnc).1
    have hmin : 2≤rawInner x y z := by
      have hy2 : y=2*(y/2) := by omega
      have hzero : zeroDigits y=zeroDigits (y/2)+1 := by
        conv => lhs; rw [hy2,zeroDigits_even _ (by omega)]
      have hp : 0<2^zeroDigits (y/2) := Nat.pow_pos (by decide)
      rw [hm,hzero,Nat.pow_succ]
      omega
    have hn : inner x y z≠1 := fun h =>
      hnot ⟨hrem,(identical_even_single_middle _ _ _ hy' hnc hy hye).mp h⟩
    have hh := inner_equals_raw_sub x y z
    rw [hrem] at hh
    exact ulam_false_of_multiple_inner _ _ _ (by omega)
  · have hrem' : removed x y z=0 := by
      unfold removed at *
      by_cases h' : x+z=y ∧ noCarry x z=true <;> simp_all
    have hi : inner x y z=rawInner x y z := by rw [inner_equals_raw_sub,hrem',Nat.sub_zero]
    by_cases h₀ : rawInner x y z=0
    · obtain ⟨hx,hz⟩ := raw_zero_positive_outer _ _ _ h₀
      have hl := ulam_at_free_ends (x-1) y z (x+z-2) (by omega) hprev
      have hr := ulam_at_free_ends x y (z-1) (x+z-2) (by omega) hprev
      have hh := corrected_zero_neighbors _ _ _ h₀
      rw [literal_two_one_recursion,hi,h₀]
      simp only [left,right,if_neg (show x≠0 by omega),if_neg (show z≠0 by omega),hl,hr,hh]
      cases ((inner x y (z-1)) == 1) <;> rfl
    · by_cases h₁ : rawInner x y z=1
      · obtain ⟨hx,hz,_,hL,hR⟩ := corrected_one_neighbors _ _ _ hy hev h₁
        have hl := ulam_at_free_ends (x-1) y z (x+z-2) (by omega) hprev
        have hr := ulam_at_free_ends x y (z-1) (x+z-2) (by omega) hprev
        rw [literal_two_one_recursion,hi,h₁]
        simp [left,right,show x≠0 by omega,show z≠0 by omega,hl,hr,hL,hR,asNat]
      · exact ulam_false_of_multiple_inner _ _ _ (by omega)

theorem even_baseline (y s : Nat) (hy : 0<y) (hs : s%2=0)
    (h : ¬ specialGap y ∨ s<y) : diagonalFalse y s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x z hsum
    by_cases h₀ : s=0
    · have hx : x=0 := by omega
      have hz : z=0 := by omega
      subst x
      subst z
      exact zero_outer_rejected y
    · have hsmall : ¬ specialGap y ∨ s-2<y := by
        rcases h with hn|hl
        · exact .inl hn
        · exact .inr (by omega)
      have hd := ih (s-2) (by omega) (by omega) hsmall
      rw [← hsum] at hd
      apply even_diagonal_step _ _ _ hy (by omega) (by omega) hd
      rintro ⟨he,hex⟩
      rcases h with hn|hlt
      · exact hn hex
      · have := (removed_case _ _ _ he).1
        omega

theorem raw_gap_increment (x z q : Nat) (h : (x+z)%2=1) :
    rawInner x (2*q+1) z = rawInner x (2*q) z := by
  rcases parity_forms x with ⟨a,rfl|rfl⟩ <;> rcases parity_forms z with ⟨b,rfl|rfl⟩
  · omega
  · have hl := raw_halve_odd a q b false true
    have hr := raw_halve_even a q b false true
    simp at hl hr
    rw [hl,hr]
  · have hl := raw_halve_odd a q b true false
    have hr := raw_halve_even a q b true false
    simp at hl hr
    rw [hl,hr]
  · omega

theorem dvd_cancel_two {a b : Nat} : (2*a∣2*b) ↔ a∣b :=
  ⟨Nat.dvd_of_mul_dvd_mul_left (by decide),Nat.mul_dvd_mul_left 2⟩

theorem allones_raw (x z k : Nat) :
    rawInner x (2^k-1) z=1 ↔ 2^k∣x+z+1 := by
  induction k generalizing x z with
  | zero =>
    simp [rawInner,rawPred,List.range_succ,noCarry_zero_left,noCarry_zero_right]
  | succ k ih =>
    have hp : 0<2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ', show 2*2^k-1=2*(2^k-1)+1 by omega]
    rcases parity_forms x with ⟨a,rfl|rfl⟩ <;> rcases parity_forms z with ⟨b,rfl|rfl⟩
    · have h := raw_halve_odd a (2^k-1) b false false
      simp at h
      rw [h]
      constructor
      · omega
      · intro H
        have h' : 2∣2*a+2*b+1 := Nat.dvd_trans (Nat.dvd_mul_right 2 _) H
        omega
    · have h := raw_halve_odd a (2^k-1) b false true
      simp at h
      rw [h,ih,show 2*a+(2*b+1)+1=2*(a+b+1) by omega,dvd_cancel_two]
    · have h := raw_halve_odd a (2^k-1) b true false
      simp at h
      rw [h,ih,show 2*a+1+2*b+1=2*(a+b+1) by omega,dvd_cancel_two]
    · have h := raw_halve_odd a (2^k-1) b true true
      simp at h
      rw [h]
      constructor
      · omega
      · intro H
        have h' : 2∣2*a+1+(2*b+1)+1 := Nat.dvd_trans (Nat.dvd_mul_right 2 _) H
        omega

theorem allones_disjoint (x z k : Nat) (h : x+z=2^k-1) : noCarry x z=true := by
  induction k generalizing x z with
  | zero =>
    have hx : x=0 := by omega
    have hz : z=0 := by omega
    simp [hx,hz,noCarry_zero_left]
  | succ k ih =>
    have hp : 0<2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ',show 2*2^k-1=2*(2^k-1)+1 by omega] at h
    rcases parity_forms x with ⟨a,rfl|rfl⟩ <;> rcases parity_forms z with ⟨b,rfl|rfl⟩
    · omega
    · rw [digits01]
      exact ih a b (by omega)
    · rw [digits10]
      exact ih a b (by omega)
    · omega

#print axioms even_baseline
#print axioms allones_raw

end UlamTwoLiteral

