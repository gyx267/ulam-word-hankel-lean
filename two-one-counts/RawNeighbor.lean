import SameCutCarry

/-! Raw middle-cut behavior upon decrementing either outer zero run. -/
namespace UlamTwoLiteral
open UlamStructure

theorem range_reverse_map (n : Nat) :
    (List.range (n+1)).map (fun i => n-i) = (List.range (n+1)).reverse := by
  induction n with
  | zero => decide
  | succ n ih =>
    conv => lhs; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    conv => rhs; rw [List.range_succ, List.reverse_append]
    simp [Function.comp_def, Nat.succ_sub_succ_eq_sub, ih]

theorem raw_swap (x y z : Nat) : rawInner x y z = rawInner z y x := by
  unfold rawInner
  conv => lhs; rw [←List.countP_reverse, ←range_reverse_map, List.countP_map]
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  change rawPred x y z (y-i) = true ↔ rawPred z y x i = true
  simp only [rawPred, show y-(y-i)=i by omega, Bool.and_eq_true]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa only [noCarry_comm z] using h₂, by simpa only [noCarry_comm i] using h₁⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa only [noCarry_comm x] using h₂, by simpa only [noCarry_comm z] using h₁⟩

theorem rawPrev_swap (x y z : Nat) : rawPrev x y z = rawPrev z y x := by
  cases y with
  | zero => rfl
  | succ y => rw [rawPrev_inverse,rawPrev_inverse,raw_swap]

def prevPred (x y z i : Nat) : Bool := decide (i<y) && rawPred x (y-1) z i

theorem prev_embed (x y z : Nat) :
    (List.range (y+1)).countP (prevPred x y z) = rawPrev x y z := by
  rw [List.range_succ,List.countP_append,List.countP_singleton]
  have h : prevPred x y z y = false := by simp [prevPred]
  rw [h]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero]
  apply List.countP_congr
  intro i hi
  simp [prevPred,List.mem_range.mp hi]

theorem noCarry_pascal_predecessor (x t : Nat) (hx : 0<x) (ht : 0<t) :
    noCarry x t = Bool.xor (noCarry (x-1) t) (noCarry x (t-1)) := by
  have h := noCarry_pascal (x-1) (t-1)
  rwa [show x-1+1=x by omega,show t-1+1=t by omega] at h

theorem noCarry_left_xor (x t : Nat) (hx : 0<x) :
    noCarry (x-1) t = Bool.xor (noCarry x t) (decide (0<t) && noCarry x (t-1)) := by
  by_cases ht : 0<t
  · simp only [decide_eq_true_eq.mpr ht,Bool.true_and]
    rw [noCarry_pascal_predecessor _ _ hx ht, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have ht' : t=0 := by omega
    simp [ht',noCarry_zero_right]

theorem pred_left_xor (x y z i : Nat) (hx : 0<x) (hi : i≤y) :
    rawPred (x-1) y z i = Bool.xor (rawPred x y z i) (prevPred x y z i) := by
  unfold rawPred prevPred
  rw [noCarry_left_xor _ _ hx]
  change (Bool.xor (noCarry x (y-i)) (decide (0<y-i) && noCarry x (y-i-1)) && noCarry i z) =
    Bool.xor (noCarry x (y-i) && noCarry i z)
      (decide (i<y) && (noCarry x (y-1-i) && noCarry i z))
  rw [show y-i-1=y-1-i by omega]
  simp only [show (0<y-i) ↔ i<y by omega]
  cases (decide (i<y)) <;> cases (noCarry x (y-i)) <;> cases (noCarry x (y-1-i)) <;>
    cases (noCarry i z) <;> rfl

theorem xor_count_disjoint {α : Type} (l : List α) (p q : α→Bool)
    (h : ∀ i∈l, (p i && q i)=false) :
    l.countP (fun i => Bool.xor (p i) (q i)) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hₐ := h a (by simp)
    have hl := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.countP_cons,hl]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem raw_left_small (x y z : Nat) (hx : 0<x)
    (h : rawInner x y z=0 ∨ rawInner x y z + rawPrev x y z≤1) :
    rawInner (x-1) y z = rawInner x y z + rawPrev x y z := by
  unfold rawInner at *
  rw [←prev_embed] at h ⊢
  have hcongr :
      (List.range (y+1)).countP (rawPred (x-1) y z) =
      (List.range (y+1)).countP (fun i => Bool.xor (rawPred x y z i) (prevPred x y z i)) := by
    apply List.countP_congr
    intro i hi
    rw [pred_left_xor _ _ _ _ hx (by have := List.mem_range.mp hi; omega)]
  rw [hcongr]
  apply xor_count_disjoint
  intro i hi
  cases hp : rawPred x y z i <;> cases hq : prevPred x y z i <;> simp [hp,hq]
  have h₁ : 0<(List.range (y+1)).countP (rawPred x y z) :=
    List.countP_pos_iff.mpr ⟨i,hi,hp⟩
  have h₂ : 0<(List.range (y+1)).countP (prevPred x y z) :=
    List.countP_pos_iff.mpr ⟨i,hi,hq⟩
  omega

theorem raw_right_small (x y z : Nat) (hz : 0<z)
    (h : rawInner x y z=0 ∨ rawInner x y z + rawPrev x y z≤1) :
    rawInner x y (z-1) = rawInner x y z + rawPrev x y z := by
  have hh := raw_left_small z y x hz
  rw [raw_swap (z-1),raw_swap z,rawPrev_swap z] at hh
  exact hh h

theorem raw_left_positive (y z : Nat) : 0<rawInner 0 y z := by
  exact List.countP_pos_iff.mpr ⟨0,List.mem_range.mpr (by omega),
    by simp [rawPred,noCarry_zero_left]⟩

theorem raw_right_positive (x y : Nat) : 0<rawInner x y 0 := by
  rw [raw_swap]
  exact raw_left_positive _ _

theorem rawPrev_at_positive (x y z : Nat) (hy : 0<y) : rawPrev x y z = rawInner x (y-1) z := by
  conv => lhs; rw [show y=(y-1)+1 by omega,rawPrev_inverse]

theorem raw_zero_positive_outer (x y z : Nat) (h : rawInner x y z=0) : 0<x ∧ 0<z := by
  constructor
  · by_cases hx : x=0
    · subst x
      have := raw_left_positive y z
      omega
    · omega
  · by_cases hz : z=0
    · subst z
      have := raw_right_positive x y
      omega
    · omega

theorem removed_sync (x y z : Nat) (h : rawInner x y z=0) :
    removed (x-1) y z = removed x y (z-1) := by
  obtain ⟨hx,hz⟩ := raw_zero_positive_outer x y z h
  have hP := noCarry_pascal_predecessor x z hx hz
  unfold removed
  have hh : x-1+z=y ↔ x+(z-1)=y := by omega
  by_cases hg : x-1+z=y
  · have hg' := hh.mp hg
    by_cases hl : noCarry (x-1) z = true
    · have hr : noCarry x (z-1) = true := by
        by_cases hr' : noCarry x (z-1) = true
        · exact hr'
        · have hfalse := Bool.eq_false_iff.mpr hr'
          have htrue : noCarry x z = true := by rw [hP,hl,hfalse]; rfl
          have hj : x-1<y+1 := by omega
          have hp : rawPred x y z (x-1) = true := by
            unfold rawPred
            rw [show y-(x-1)=z by omega,htrue,hl]
            rfl
          have hc : 0<rawInner x y z := List.countP_pos_iff.mpr ⟨x-1,List.mem_range.mpr hj,hp⟩
          omega
      simp [hg,hg',hl,hr]
    · have hr : ¬ noCarry x (z-1) = true := by
        intro hr'
        have hfalse := Bool.eq_false_iff.mpr hl
        have htrue : noCarry x z = true := by rw [hP,hfalse,hr']; rfl
        have hj : x<y+1 := by omega
        have hp : rawPred x y z x = true := by
          unfold rawPred
          rw [show y-x=z-1 by omega,hr',htrue]
          rfl
        have hc : 0<rawInner x y z := List.countP_pos_iff.mpr ⟨x,List.mem_range.mpr hj,hp⟩
        omega
      simp [hg,hg',hl,hr]
  · have hg' : x+(z-1)≠y := fun h' => hg (hh.mpr h')
    simp [hg,hg']

theorem corrected_zero_neighbors (x y z : Nat) (h : rawInner x y z=0) :
    inner (x-1) y z = inner x y (z-1) := by
  obtain ⟨hx,hz⟩ := raw_zero_positive_outer x y z h
  rw [inner_equals_raw_sub, inner_equals_raw_sub,
      raw_left_small _ _ _ hx (.inl h), raw_right_small _ _ _ hz (.inl h), removed_sync _ _ _ h]

/-- Even outside parity and a unique raw split force even gap, positive
outside runs, and a unique corrected split in each immediate neighbor. -/
theorem corrected_one_neighbors (x y z : Nat) (hy : 0<y) (hs : (x+z)%2=0)
    (h : rawInner x y z=1) :
    0<x ∧ 0<z ∧ y%2=0 ∧ inner (x-1) y z=1 ∧ inner x y (z-1)=1 := by
  rcases parity_forms x with ⟨a,rfl|rfl⟩ <;> rcases parity_forms z with ⟨b,rfl|rfl⟩
  · rcases parity_forms y with ⟨q,rfl|rfl⟩
    · have hq : 0<q := by omega
      have h₁ := raw_halve_even a q b false false
      simp at h₁
      have hh : rawInner a q b + rawPrev a q b=1 := by omega
      have ha : 0<a := by
        by_cases ha : a=0
        · subst a
          have hmain := raw_left_positive q b
          have hprev := raw_left_positive (q-1) b
          rw [rawPrev_at_positive _ _ _ hq] at hh
          omega
        · omega
      have hb : 0<b := by
        by_cases hb : b=0
        · subst b
          have hmain := raw_right_positive a q
          have hprev := raw_right_positive a (q-1)
          rw [rawPrev_at_positive _ _ _ hq] at hh
          omega
        · omega
      have hl₁ := raw_left_small a q b ha (.inr (by omega))
      have hr₁ := raw_right_small a q b hb (.inr (by omega))
      have hl₂ := raw_halve_even (a-1) q b true false
      have hr₂ := raw_halve_even a q (b-1) false true
      simp at hl₂ hr₂
      have hl : rawInner (2*a-1) (2*q) (2*b)=1 := by
        rw [show 2*a-1=2*(a-1)+1 by omega,hl₂,hl₁,hh]
      have hr : rawInner (2*a) (2*q) (2*b-1)=1 := by
        rw [show 2*b-1=2*(b-1)+1 by omega,hr₂,hr₁,hh]
      refine ⟨by omega,by omega,by omega,?_ ,?_⟩
      · rw [inner_equals_raw_sub,hl,removed,if_neg (by intro h'; have := h'.1; omega)]
      · rw [inner_equals_raw_sub,hr,removed,if_neg (by intro h'; have := h'.1; omega)]
    · have h₂ := raw_halve_odd a q b false false
      simp at h₂
      omega
  · omega
  · omega
  · rcases parity_forms y with ⟨q,rfl|rfl⟩
    · have h₁ := raw_halve_even a q b true true
      simp at h₁
      have hh : rawInner a q b=1 := by omega
      have hl₂ := raw_halve_even a q b false true
      have hr₂ := raw_halve_even a q b true false
      simp at hl₂ hr₂
      refine ⟨by omega,by omega,by omega,?_ ,?_⟩
      · rw [inner_equals_raw_sub,removed,show 2*a+1-1=2*a by omega,hl₂,hh,
          if_neg (by intro h'; have := h'.1; omega)]
      · rw [inner_equals_raw_sub,removed,show 2*b+1-1=2*b by omega,hr₂,hh,
          if_neg (by intro h'; have := h'.1; omega)]
    · have h₂ := raw_halve_odd a q b true true
      simp at h₂
      omega

#print axioms corrected_zero_neighbors
#print axioms corrected_one_neighbors

end UlamTwoLiteral

