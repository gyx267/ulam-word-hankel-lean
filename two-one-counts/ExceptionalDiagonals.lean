import EvenBaseline

/-! The exceptional gap y=2^k-2: literal behavior on the transition diagonals. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure

def width (k : Nat) : Nat := 2^k
def gap (k : Nat) : Nat := width k-2

theorem width_ge_four (k : Nat) (hk : 2≤k) : 4≤width k :=
  Nat.pow_le_pow_right (n:=2) (by decide) hk

theorem width_even (k : Nat) (hk : 0<k) : width k%2=0 := by
  cases k with
  | zero => omega
  | succ k => unfold width; rw [Nat.pow_succ']; omega

theorem width_step (k : Nat) (hk : 0<k) : width k=2*width (k-1) := by
  cases k with
  | zero => omega
  | succ k => unfold width; rw [Nat.pow_succ']; rfl

theorem inner_of_sum_ne (x y z : Nat) (h : x+z≠y) : inner x y z=rawInner x y z := by
  rw [inner_equals_raw_sub]
  simp [removed,h]

theorem left_unit (x y z : Nat) (hx : 0<x) (h : ulam (twoWord (x-1) y z)=true) :
    left x y z=1 := by simp [left,show x≠0 by omega,h,asNat]

theorem right_unit (x y z : Nat) (hz : 0<z) (h : ulam (twoWord x y (z-1))=true) :
    right x y z=1 := by simp [right,show z≠0 by omega,h,asNat]

theorem ulam_multiple (x y z : Nat) (h : 2≤left x y z+inner x y z+right x y z) :
    ulam (twoWord x y z)=false := by
  rw [literal_two_one_recursion]
  simp [show left x y z+inner x y z+right x y z≠1 by omega]

theorem removed_swap (x y z : Nat) : removed x y z = removed z y x := by
  unfold removed
  rw [Nat.add_comm x z,noCarry_comm x z]

theorem ulam_two_swap (x y z : Nat) : ulam (twoWord x y z)=ulam (twoWord z y x) := by
  have hl : left x y z=right z y x := by
    unfold left right
    split
    · rfl
    · rw [ulam_two_swap (x-1) y z]
  have hr : right x y z=left z y x := by
    unfold left right
    split
    · rfl
    · rw [ulam_two_swap x y (z-1)]
  have hi : inner x y z = inner z y x := by
    rw [inner_equals_raw_sub,inner_equals_raw_sub,raw_swap,removed_swap]
  rw [literal_two_one_recursion,literal_two_one_recursion,hl,hr,hi]
  congr 1
  omega
termination_by x+z
decreasing_by all_goals omega

theorem raw_odd_at_gap (k x z : Nat) (hk : 2≤k) (hs : (x+z)%2=1) :
    rawInner x (gap k) z=1 ↔ width k∣x+z+1 := by
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  let q := (width k-2)/2
  have h₁ : gap k=2*q := by unfold gap q; omega
  have h₂ : width k-1=2*q+1 := by dsimp [q]; omega
  rw [h₁,←raw_gap_increment x z q hs,←h₂]
  exact allones_raw x z k

theorem gap_lower_odd (k x z : Nat) (hk : 2≤k) (ho : (x+z)%2=1) (hs : x+z<gap k) :
    ulam (twoWord x (gap k) z)=false := by
  have hM := width_ge_four k hk
  have hp : 0<gap k := by unfold gap; omega
  have hd := even_baseline (gap k) (x+z-1) hp (by omega) (.inr (by omega))
  rw [ulam_at_free_ends _ _ _ _ (by omega) hd,inner_of_sum_ne _ _ _ (by omega)]
  have hn : rawInner x (gap k) z≠1 := by
    intro h
    have hle := Nat.le_of_dvd (by omega : 0<x+z+1) ((raw_odd_at_gap k x z hk ho).mp h)
    unfold gap at hs
    omega
  simp [hn]

theorem gap_first (k x z : Nat) (hk : 2≤k) (hs : x+z=gap k) :
    ulam (twoWord x (gap k) z)=decide (x%2=0 ∧ z%2=0) := by
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  have hp : 0<gap k := by unfold gap; omega
  have hG : gap k%2=0 := by unfold gap; omega
  by_cases hx : x%2=0
  · have hz : z%2=0 := by omega
    have hnc : noCarry x z=true := by
      let a := x/2
      let b := z/2
      have hxa : x=2*a := by dsimp [a]; omega
      have hzb : z=2*b := by dsimp [b]; omega
      have hMk := width_step k (by omega)
      have hsum : 2*a+2*b=2*width (k-1)-2 := by rw [←hxa,←hzb,hs,gap,hMk]
      rw [hxa,hzb,digits00]
      apply allones_disjoint a b (k-1)
      change a+b=width (k-1)-1
      omega
    have hi := (identical_even_single_middle x (gap k) z hs hnc hp hG).2 ⟨k,hk,rfl⟩
    have hd : diagonalFalse (gap k) (gap k-1) := by
      intro a b hab
      exact gap_lower_odd k a b hk (by omega) (by omega)
    rw [ulam_at_free_ends _ _ _ _ (by omega) hd,hi]
    simp [hx,hz]
  · have hz : z%2=1 := by omega
    have hnc : noCarry x z=false := by
      let a := x/2
      let b := z/2
      have ha : x=2*a+1 := by dsimp [a]; omega
      have hb : z=2*b+1 := by dsimp [b]; omega
      rw [ha,hb,digits11]
    have hprev := even_baseline (gap k) (x+z-2) hp (by omega) (.inr (by omega))
    have hu := even_diagonal_step x (gap k) z hp (by omega) (by unfold gap at hs; omega) hprev (by
      intro h
      have := (removed_case _ _ _ h.1).2
      simp [hnc] at this)
    simpa [hx] using hu

theorem gap_next (k x z : Nat) (hk : 2≤k) (hs : x+z=width k-1) :
    ulam (twoWord x (gap k) z)=false := by
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  have hi : inner x (gap k) z=1 := by
    rw [inner_of_sum_ne _ _ _ (by unfold gap; omega)]
    apply (raw_odd_at_gap k x z hk (by omega)).2
    rw [show x+z+1=width k by omega]
    exact Nat.dvd_refl _
  apply ulam_multiple
  by_cases hx : x%2=1
  · have hz : z%2=0 := by omega
    have hu := gap_first k (x-1) z hk (by unfold gap; omega)
    have h : ulam (twoWord (x-1) (gap k) z)=true := by
      simpa [show (x-1)%2=0 by omega,hz] using hu
    have hleft := left_unit _ _ _ (by omega) h
    omega
  · have hxe : x%2=0 := by omega
    have hze : z%2=1 := by omega
    have hu := gap_first k x (z-1) hk (by unfold gap; omega)
    have h : ulam (twoWord x (gap k) (z-1))=true := by
      simpa [hxe,show (z-1)%2=0 by omega] using hu
    have hright := right_unit _ _ _ (by omega) h
    omega

theorem fits_le {u v : Nat} (h : fits u v=true) : u≤v := by
  have h' : u &&& v=u := by simpa [fits] using h
  rw [←h']
  exact Nat.and_le_right

theorem mask_sum_unique (k x y z : Nat) (hy : y<2^k)
    (h : allowed k x + allowed k z=y) : rawInner x y z=1 := by
  rw [raw_eq_submask_count _ _ _ _ hy]
  have hc := count_range_eq (allowed k z) (y+1)
  rw [if_pos (show allowed k z<y+1 by omega)] at hc
  conv => rhs; rw [←hc]
  apply List.countP_congr
  intro q hq
  have hq' := List.mem_range.mp hq
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hl,hr⟩
    have hl' := fits_le hl
    have hr' := fits_le hr
    omega
  · intro hq
    rw [hq,show y-allowed k z=allowed k x by omega]
    simp [fits]

theorem raw_at_center_positive (k x z : Nat) (hk : 2≤k) (hs : x+z=width k)
    (hx : 0<x) (hz : 0<z) : rawInner x (gap k) z=1 := by
  have hM := width_ge_four k hk
  have hxM : x<2^k := by change x<width k; omega
  have hzM : z<2^k := by change z<width k; omega
  apply mask_sum_unique
  · change gap k<width k
    unfold gap
    omega
  · unfold allowed
    rw [Nat.mod_eq_of_lt hxM,Nat.mod_eq_of_lt hzM]
    change width k-(x+1)+(width k-(z+1))=gap k
    unfold gap
    omega

theorem raw_count_at_least_two (x y z i j : Nat) (hi : i≤y) (hj : j≤y) (hn : i≠j)
    (h₁ : rawPred x y z i=true) (h₂ : rawPred x y z j=true) :
    2≤rawInner x y z := by
  have h := bool_partition_count (List.range (y+1)) (rawPred x y z) (fun q => decide (q=i))
  have hi' : 0<(List.range (y+1)).countP (fun q => rawPred x y z q && decide (q=i)) :=
    List.countP_pos_iff.mpr ⟨i,List.mem_range.mpr (by omega),by simp [h₁]⟩
  have hj' : 0<(List.range (y+1)).countP (fun q => rawPred x y z q && !decide (q=i)) :=
    List.countP_pos_iff.mpr ⟨j,List.mem_range.mpr (by omega),by simp [h₂,Ne.symm hn]⟩
  unfold rawInner
  omega

theorem limited_mask_reduce (k x u : Nat) (hu : u<2^k) :
    noCarry x u = noCarry (x%2^k) u := by
  rw [noCarry_eq_fits k x u hu,noCarry_eq_fits k (x%2^k) u hu]
  simp [allowed,Nat.mod_mod]

theorem noCarry_width (k u : Nat) (hu : u<width k) : noCarry (width k) u=true := by
  rw [limited_mask_reduce k _ _ hu,show width k%2^k=0 by exact Nat.mod_self _,noCarry_zero_left]

theorem noCarry_width_succ_two (k : Nat) (hk : 2≤k) : noCarry (width k+1) 2=true := by
  have hM := width_ge_four k hk
  rw [limited_mask_reduce k _ _ (show 2<width k by omega)]
  have he : (width k+1)%2^k=1 := by
    change (width k+1)%width k=1
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1<width k)]
  rw [he]
  decide

theorem gap_center_endpoint (k : Nat) (hk : 2≤k) :
    ulam (twoWord 0 (gap k) (width k))=false := by
  have hM := width_ge_four k hk
  have hr : 2≤rawInner 0 (gap k) (width k) := by
    apply raw_count_at_least_two _ _ _ 0 1 (by unfold gap; omega) (by unfold gap; omega) (by decide)
    · simp [rawPred,noCarry_zero_left]
    · simp [rawPred,noCarry_zero_left,noCarry_comm 1,noCarry_width k 1 (by omega)]
  apply ulam_false_of_multiple_inner
  rw [inner_of_sum_ne _ _ _ (by unfold gap; omega)]
  exact hr

theorem gap_center (k x z : Nat) (hk : 2≤k) (hs : x+z=width k) :
    ulam (twoWord x (gap k) z)=decide (0<x ∧ 0<z) := by
  by_cases hx : 0<x
  · by_cases hz : 0<z
    · have hM := width_ge_four k hk
      have hd : diagonalFalse (gap k) (width k-1) :=
        fun a b hab => gap_next k a b hk hab
      rw [ulam_at_free_ends _ _ _ _ (by omega) hd,
        inner_of_sum_ne _ _ _ (by unfold gap; omega),raw_at_center_positive _ _ _ hk hs hx hz]
      simp [hx,hz]
    · have hz0 : z=0 := by omega
      subst z
      have he : x=width k := by omega
      subst x
      rw [ulam_two_swap]
      simpa using gap_center_endpoint k hk
  · have hx0 : x=0 := by omega
    subst x
    have he : z=width k := by omega
    subst z
    simpa using gap_center_endpoint k hk

theorem gap_following_endpoint (k : Nat) (hk : 2≤k) :
    ulam (twoWord 0 (gap k) (width k+1))=false := by
  have hM := width_ge_four k hk
  have hr : 2≤rawInner 0 (gap k) (width k+1) := by
    apply raw_count_at_least_two _ _ _ 0 2 (by unfold gap; omega) (by unfold gap; omega) (by decide)
    · simp [rawPred,noCarry_zero_left]
    · simp [rawPred,noCarry_zero_left,noCarry_comm 2,noCarry_width_succ_two k hk]
  apply ulam_false_of_multiple_inner
  rw [inner_of_sum_ne _ _ _ (by unfold gap; omega)]
  exact hr

theorem gap_following_near_endpoint (k : Nat) (hk : 2≤k) :
    ulam (twoWord 1 (gap k) (width k))=false := by
  have hM := width_ge_four k hk
  have hp : gap k < width k := by unfold gap; omega
  have hC : 0<rawInner 1 (gap k) (width k) := by
    apply List.countP_pos_iff.mpr
    refine ⟨gap k,List.mem_range.mpr (by omega),?_⟩
    simp [rawPred,noCarry_zero_right,noCarry_comm (gap k),noCarry_width k (gap k) hp]
  have hu := gap_center k 1 (width k-1) hk (by omega)
  have hR := right_unit 1 (gap k) (width k) (by omega)
    (by simpa [show 0<width k-1 by omega] using hu)
  have hi := inner_of_sum_ne 1 (gap k) (width k) (by unfold gap; omega)
  apply ulam_multiple
  omega

theorem gap_following (k x z : Nat) (hk : 2≤k) (hs : x+z=width k+1) :
    ulam (twoWord x (gap k) z)=false := by
  have hM := width_ge_four k hk
  by_cases hx : x=0
  · subst x
    have hz : z=width k+1 := by omega
    rw [hz]
    exact gap_following_endpoint k hk
  by_cases hz : z=0
  · subst z
    have hx : x=width k+1 := by omega
    rw [hx,ulam_two_swap]
    exact gap_following_endpoint k hk
  by_cases hx1 : x=1
  · subst x
    have hzM : z=width k := by omega
    rw [hzM]
    exact gap_following_near_endpoint k hk
  by_cases hz1 : z=1
  · subst z
    have hxM : x=width k := by omega
    rw [hxM,ulam_two_swap]
    exact gap_following_near_endpoint k hk
  have hl := left_unit x (gap k) z (by omega) (by
    simpa [show 0<x-1 by omega,show 0<z by omega] using gap_center k (x-1) z hk (by omega))
  have hr := right_unit x (gap k) z (by omega) (by
    simpa [show 0<x by omega,show 0<z-1 by omega] using gap_center k x (z-1) hk (by omega))
  exact ulam_multiple _ _ _ (by omega)

theorem gap_width_not_div_two_more (k : Nat) (hk : 2≤k) :
    ¬ width k ∣ width k + 2 := by
  intro h
  have h' := Nat.dvd_sub h (Nat.dvd_refl (width k))
  rw [show width k+2-width k=2 by omega] at h'
  have hle := Nat.le_of_dvd (by decide : 0<2) h'
  have hM := width_ge_four k hk
  omega

theorem gap_resume (k x z : Nat) (hk : 2≤k) (hs : x+z=width k+2) :
    ulam (twoWord x (gap k) z)=false := by
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  rw [ulam_at_free_ends _ _ _ (width k+1) (by omega)
    (fun a b h => gap_following k a b hk h), inner_of_sum_ne _ _ _ (by unfold gap; omega)]
  have hnot : rawInner x (gap k) z≠1 := by
    intro h
    obtain ⟨hx,_,_,hn,_⟩ := corrected_one_neighbors x (gap k) z (by unfold gap; omega) (by omega) h
    rw [inner_of_sum_ne _ _ _ (by unfold gap; omega)] at hn
    have hv := (raw_odd_at_gap k (x-1) z hk (by omega)).mp hn
    rw [show x-1+z+1=width k+2 by omega] at hv
    exact gap_width_not_div_two_more k hk hv
  simp [hnot]

theorem gap_above (k s : Nat) (hk : 2≤k) (hs : width k+2≤s) (he : s%2=0) :
    diagonalFalse (gap k) s := by
  have hM := width_ge_four k hk
  have hE := width_even k (by omega)
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x z hsum
    by_cases hEq : s=width k+2
    · exact gap_resume k x z hk (hsum.trans hEq)
    · have hp := ih (s-2) (by omega) (by omega) (by omega)
      rw [←hsum] at hp
      apply even_diagonal_step _ _ _ (by unfold gap; omega) (by omega) (by omega) hp
      intro h
      have h' := (removed_case _ _ _ h.1).1
      unfold gap at h'
      omega

/-- Complete classification of the literal Ulam words with an even sum of
the outer zero-run lengths. All other gaps are excluded. -/
theorem even_outer_classification (x y z : Nat) (he : (x+z)%2=0) :
    ulam (twoWord x y z)=true ↔ ∃ k, 2≤k ∧ y=gap k ∧
      ((x+z=gap k ∧ x%2=0 ∧ z%2=0) ∨ (x+z=width k ∧ 0<x ∧ 0<z)) := by
  constructor
  · intro h
    by_cases hy : y=0
    · rw [hy,adjacent_rule,he] at h
      simp at h
    by_cases hs : specialGap y
    · obtain ⟨k,hk,hk'⟩ := hs
      change y=gap k at hk'
      subst y
      have hM := width_ge_four k hk
      have hE := width_even k (by omega)
      refine ⟨k,hk,rfl,?_⟩
      by_cases hsmall : x+z<gap k
      · have hf := even_baseline (gap k) (x+z) (by unfold gap; omega) he (.inr hsmall) x z rfl
        simp [hf] at h
      by_cases hfirst : x+z=gap k
      · rw [gap_first k x z hk hfirst,decide_eq_true_eq] at h
        exact .inl ⟨hfirst,h⟩
      by_cases hcenter : x+z=width k
      · rw [gap_center k x z hk hcenter,decide_eq_true_eq] at h
        exact .inr ⟨hcenter,h⟩
      · have hgt : width k+2≤x+z := by unfold gap at *; omega
        have hf := gap_above k (x+z) hk hgt he x z rfl
        simp [hf] at h
    · have hf := even_baseline y (x+z) (by omega) he (.inl hs) x z rfl
      simp [hf] at h
  · rintro ⟨k,hk,rfl,h⟩
    rcases h with ⟨hs,hx,hz⟩ | ⟨hs,hx,hz⟩
    · rw [gap_first k x z hk hs]
      exact decide_eq_true_eq.mpr ⟨hx,hz⟩
    · rw [gap_center k x z hk hs]
      exact decide_eq_true_eq.mpr ⟨hx,hz⟩

#print axioms gap_center
#print axioms even_outer_classification

end UlamTwoLiteral

