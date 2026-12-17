import SingleOne

/-!
An exact bridge out of the literal Ulam recursion for words with two ones.
The abstract aggregate recurrence and its dyadic closed form are not used here.
-/

namespace UlamTwoLiteral
open UlamGrowth UlamStructure

/-- The left, middle and right zero counts are x, y and z, respectively. -/
def twoWord (x y z : Nat) : Word := zeros x ++ [true] ++ zeros y ++ [true] ++ zeros z

@[simp] theorem twoWord_len (x y z : Nat) : (twoWord x y z).length = x+y+z+2 := by
  simp [twoWord]
  omega

theorem zeros_ne_twoWord (j x y z : Nat) : zeros j ≠ twoWord x y z := by
  intro h
  have ht : true ∈ twoWord x y z := by simp [twoWord]
  rw [← h] at ht
  simp [zeros] at ht

theorem oneWord_firstTrue (a b : Nat) : (oneWord a b).idxOf true = a := by
  unfold oneWord
  rw [List.append_assoc, List.idxOf_append]
  simp [zeros]

theorem oneWord_eq_iff (a b c d : Nat) : oneWord a b = oneWord c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have ha := congrArg (fun w : Word => w.idxOf true) h
    simp only [oneWord_firstTrue] at ha
    have hb := congrArg List.length h
    simp only [oneWord_len] at hb
    exact ⟨ha, by omega⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem left_factor (x y z j : Nat) (hj : j ≤ x) :
    twoWord x y z = zeros j ++ twoWord (x-j) y z := by
  have h : zeros j ++ zeros (x-j) = zeros x := by
    simp [zeros, show j+(x-j)=x by omega]
  simpa only [twoWord, List.append_assoc] using
    congrArg (fun w => w ++ [true] ++ zeros y ++ [true] ++ zeros z) h.symm

theorem inner_factor (x y z q : Nat) (hq : q ≤ y) :
    twoWord x y z = oneWord x (y-q) ++ oneWord q z := by
  have h : zeros (y-q) ++ zeros q = zeros y := by
    simp [zeros, show y-q+q=y by omega]
  simpa only [twoWord, oneWord, List.append_assoc] using
    congrArg (fun w => zeros x ++ [true] ++ w ++ [true] ++ zeros z) h.symm

theorem right_factor (x y z l : Nat) (hl : l ≤ z) :
    twoWord x y z = twoWord x y (z-l) ++ zeros l := by
  have h : zeros (z-l) ++ zeros l = zeros z := by
    simp [zeros, show z-l+l=z by omega]
  simpa only [twoWord, List.append_assoc] using
    congrArg (fun w => zeros x ++ [true] ++ zeros y ++ [true] ++ w) h.symm

theorem eval_at_append (a b : Word) (ha : 0 < a.length) :
    evalCut (a++b) b.length = (decide (a ≠ b) && ulam a && ulam b) := by
  have hl : b.length < a.length + b.length := by omega
  simp only [evalCut, List.length_append, if_pos hl, Nat.add_sub_cancel,
    List.take_left, List.drop_left]

def rawPred (x y z q : Nat) : Bool := noCarry x (y-q) && noCarry q z
def samePred (x y z q : Nat) : Bool := decide (x=q ∧ y-q=z)
def innerPred (x y z q : Nat) : Bool := rawPred x y z q && !samePred x y z q

def rawInner (x y z : Nat) : Nat := (List.range (y+1)).countP (rawPred x y z)
def inner (x y z : Nat) : Nat := (List.range (y+1)).countP (innerPred x y z)

theorem eval_left (x y z j : Nat) (hj0 : 0 < j) (hj : j ≤ x) :
    evalCut (twoWord x y z) (x+y+z+2-j) =
      (decide (j = 1) && ulam (twoWord (x-j) y z)) := by
  have hl : (twoWord (x-j) y z).length = x+y+z+2-j := by simp; omega
  rw [← hl]
  conv => lhs; rw [left_factor x y z j hj]
  rw [eval_at_append (zeros j) _ (by simpa using hj0)]
  simp [zeros_ne_twoWord, ulam_zeros]

theorem eval_inner (x y z q : Nat) (hq : q ≤ y) :
    evalCut (twoWord x y z) (z+q+1) = innerPred x y z q := by
  have hl : (oneWord q z).length = z+q+1 := by simp; omega
  rw [← hl, inner_factor x y z q hq]
  rw [eval_at_append _ _ (by simp; omega)]
  simp only [literal_single_one_disjoint, innerPred, rawPred, samePred, oneWord_eq_iff,
    decide_not]
  ac_rfl

theorem eval_right (x y z l : Nat) (hl : l ≤ z) :
    evalCut (twoWord x y z) l =
      (decide (l=1) && ulam (twoWord x y (z-l))) := by
  have he : (zeros l).length = l := by simp
  rw [← he]
  conv => lhs; rw [right_factor x y z l hl]
  rw [eval_at_append _ (zeros l) (by simp)]
  simp [Ne.symm (zeros_ne_twoWord l x y (z-l)), ulam_zeros, Bool.and_comm]

def asNat (b : Bool) : Nat := if b then 1 else 0

def left (x y z : Nat) : Nat := if x=0 then 0 else asNat (ulam (twoWord (x-1) y z))
def right (x y z : Nat) : Nat := if z=0 then 0 else asNat (ulam (twoWord x y (z-1)))

theorem range_first (f : Nat→Bool) (n : Nat) :
    (List.range n).countP (fun i => decide (i+1=1) && f i) =
      if n=0 then 0 else asNat (f 0) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have h : (List.range n).countP (fun i => decide (i+1+1=1) && f (i+1)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro i _
      simp
    simp [Function.comp_def, h, asNat]

theorem range_last (f : Nat→Bool) (n : Nat) :
    (List.range n).countP (fun i => decide (n-i=1) && f i) =
      if n=0 then 0 else asNat (f (n-1)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.range_succ, List.countP_append]
    have h : (List.range n).countP (fun i => decide (n+1-i=1) && f i) = 0 := by
      apply List.countP_eq_zero.mpr
      intro i hi
      have hi' := List.mem_range.mp hi
      simp [show n+1-i ≠ 1 by omega]
    simp [h, show n+1-n=1 by omega, asNat]

theorem range_count_right (x y z : Nat) :
    (List.range z).countP (fun i => evalCut (twoWord x y z) (i+1)) = right x y z := by
  have h := range_first (fun _ => ulam (twoWord x y (z-1))) z
  unfold right
  rw [← h]
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [eval_right x y z (i+1) (by omega)]
  by_cases h₁ : i+1=1 <;> simp [h₁]

theorem range_count_inner (x y z : Nat) :
    (List.range (y+1)).countP (fun i => evalCut (twoWord x y z) (z+i+1)) = inner x y z := by
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [eval_inner x y z i (by omega)]

theorem range_count_left (x y z : Nat) :
    (List.range x).countP (fun i => evalCut (twoWord x y z) ((z+(y+1))+i+1)) =
      left x y z := by
  have h := range_last (fun _ => ulam (twoWord (x-1) y z)) x
  unfold left
  rw [← h]
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [show z+(y+1)+i+1=x+y+z+2-(x-i) by omega,
    eval_left x y z (x-i) (by omega) (by omega)]
  by_cases h₁ : x-i=1 <;> simp [h₁]

/-- Count all valid literal cuts, in order of increasing right-piece length. -/
theorem literal_valid_cuts (x y z : Nat) :
    (List.range ((twoWord x y z).length-1)).countP (fun i => evalCut (twoWord x y z) (i+1)) =
      left x y z + inner x y z + right x y z := by
  rw [twoWord_len, show x+y+z+2-1=z+(y+1)+x by omega,
    List.range_add (n:=z+(y+1)) (m:=x), List.range_add (n:=z) (m:=y+1)]
  simp only [List.countP_append, List.countP_map, Function.comp_def]
  rw [range_count_right, range_count_inner, range_count_left]
  omega

theorem literal_two_one_recursion (x y z : Nat) :
    ulam (twoWord x y z) = (left x y z + inner x y z + right x y z == 1) := by
  rw [ulam_rule, if_neg (by simp), literal_valid_cuts]

theorem bool_partition_count {α : Type} (s : List α) (p q : α→Bool) :
    s.countP p = s.countP (fun i => p i && q i) + s.countP (fun i => p i && !q i) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.countP_cons]
    rw [ih]
    cases p a <;> cases q a <;> simp <;> omega

theorem count_range_eq (j n : Nat) :
    (List.range n).countP (fun i => decide (i=j)) = if j<n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases hn : j<n
    · simp [hn, show j<n+1 by omega, show n≠j by omega]
    · by_cases he : n=j
      · simp [hn, he, show j<n+1 by omega]
      · simp [hn, he, show ¬ j<n+1 by omega]

/-- An identical middle cut may be counted at most once. -/
def removed (x y z : Nat) : Nat := if x+z=y ∧ noCarry x z = true then 1 else 0

theorem identical_middle_count (x y z : Nat) :
    (List.range (y+1)).countP (fun q => rawPred x y z q && samePred x y z q) =
      removed x y z := by
  by_cases h : x+z=y ∧ noCarry x z = true
  · have hq : x<y+1 := by have := h.1; omega
    unfold removed
    have hn := count_range_eq x (y+1)
    rw [if_pos hq] at hn
    rw [if_pos h]
    conv => rhs; rw [← hn]
    apply List.countP_congr
    intro q hmem
    by_cases hqx : q=x
    · subst q
      have hz : y-x=z := by have := h.1; omega
      rw [rawPred, samePred, hz, h.2]
      have hc : noCarry z x = true := by simpa only [noCarry, Nat.and_comm] using h.2
      simp [hc]
    · have hqx' : x≠q := Ne.symm hqx
      simp [samePred, hqx, hqx']
  · unfold removed
    rw [if_neg h]
    apply List.countP_eq_zero.mpr
    intro q hmem hq
    have hq' := List.mem_range.mp hmem
    simp only [rawPred, samePred, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact h ⟨by have := hq.2.1; have := hq.2.2; omega,
       by simpa only [hq.2.1, hq.2.2, noCarry, Nat.and_comm] using hq.1.1⟩

theorem inner_equals_raw_sub (x y z : Nat) : inner x y z = rawInner x y z - removed x y z := by
  have h := bool_partition_count (List.range (y+1)) (rawPred x y z) (samePred x y z)
  rw [identical_middle_count] at h
  change rawInner x y z = removed x y z + inner x y z at h
  omega

/-- All middle cuts counted by masks, with exactly the identical cut removed. -/
theorem literal_two_one_raw_recursion (x y z : Nat) :
    ulam (twoWord x y z) =
      (left x y z + (rawInner x y z - removed x y z) + right x y z == 1) := by
  rw [literal_two_one_recursion, inner_equals_raw_sub]

/-- Allowed 1-bit positions in the low k bits of an inner zero run. -/
def allowed (k x : Nat) : Nat := 2^k - (x % (2^k) + 1)

def fits (u mask : Nat) : Bool := (u &&& mask) == u

theorem allowed_bit (k x i : Nat) :
    (allowed k x).testBit i = (decide (i<k) && !x.testBit i) := by
  have hp : 0<2^k := Nat.pow_pos (by decide)
  unfold allowed
  rw [Nat.testBit_two_pow_sub_succ (Nat.mod_lt x hp)]
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i<k <;> simp [hi]

theorem noCarry_eq_fits (k x u : Nat) (hu : u<2^k) : noCarry x u = fits u (allowed k x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [noCarry, fits, beq_iff_eq]
  have hp (i : Nat) (hi : ¬ i<k) : u.testBit i = false := by
    apply Nat.testBit_lt_two_pow
    rcases Nat.eq_or_lt_of_le (show k ≤ i by omega) with rfl | hl
    · exact hu
    · exact Nat.lt_trans hu (Nat.pow_lt_pow_of_lt (by decide) hl)
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hz : (x.testBit i && u.testBit i) = false := by
      simpa [Nat.testBit_and] using congrArg (fun t : Nat => t.testBit i) h
    rw [Nat.testBit_and, allowed_bit]
    by_cases hi : i<k
    · cases hx : x.testBit i <;> cases hu' : u.testBit i <;> simp_all
    · simp [hp i hi]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hh := congrArg (fun t : Nat => t.testBit i) h
    change (u &&& allowed k x).testBit i = u.testBit i at hh
    rw [Nat.testBit_and, allowed_bit] at hh
    rw [Nat.testBit_and]
    by_cases hi : i<k
    · cases hx : x.testBit i <;> cases hu' : u.testBit i <;> simp_all
    · simp [hp i hi]

/-- Fully bounded arithmetic description of the raw (equal cuts included) count. -/
theorem raw_eq_submask_count (k x y z : Nat) (hy : y<2^k) :
    rawInner x y z = (List.range (y+1)).countP (fun q =>
      fits (y-q) (allowed k x) && fits q (allowed k z)) := by
  apply List.countP_congr
  intro q hq
  have hq' := List.mem_range.mp hq
  have hcomm : noCarry q z = noCarry z q := by simp [noCarry, Nat.and_comm]
  unfold rawPred
  rw [hcomm, noCarry_eq_fits k x (y-q) (by omega), noCarry_eq_fits k z q (by omega)]

#print axioms literal_valid_cuts
#print axioms literal_two_one_raw_recursion
#print axioms raw_eq_submask_count

end UlamTwoLiteral

