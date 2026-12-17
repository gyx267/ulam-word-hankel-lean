import Growth
import Digits
import Hankel
namespace UlamStructure
open UlamGrowth

def zeros (a : Nat) : Word := List.replicate a false
def oneWord (a b : Nat) : Word := zeros a ++ [true] ++ zeros b

@[simp] theorem zeros_len (a : Nat) : (zeros a).length = a := by simp [zeros]
@[simp] theorem oneWord_len (a b : Nat) : (oneWord a b).length = a+1+b := by simp [oneWord] <;> omega

theorem ulam_zeros (a : Nat) : ulam (zeros a) = decide (a = 1) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 1
    · subst a
      rw [ulam_rule]; rfl
    · rw [decide_eq_false_iff_not.mpr ha]
      cases h : ulam (zeros a) with
      | false => rfl
      | true =>
        by_cases hzero : a = 0
        · subst a
          rw [ulam_rule] at h
          simp [zeros] at h
        obtain ⟨j,hj,hjl,hn,hleft,hright⟩ :=
          ulam_split (w:=zeros a) (by simp; omega) h
        simp only [zeros_len] at hjl
        have ht : (zeros a).take j = zeros j := by
          simp [zeros, List.take_replicate, Nat.min_eq_left (by omega : j ≤ a)]
        have hd : (zeros a).drop j = zeros (a-j) := by simp [zeros, List.drop_replicate]
        rw [ht, ih j hjl] at hleft
        rw [hd, ih (a-j) (by omega)] at hright
        have he₁ : j = 1 := of_decide_eq_true hleft
        have he₂ : a-j = 1 := of_decide_eq_true hright
        apply False.elim
        apply hn
        rw [ht, hd, he₂, he₁]


theorem zeros_ne_oneWord (i a b : Nat) : zeros i ≠ oneWord a b := by
  intro h
  have ht : true ∈ oneWord a b := by simp [oneWord] <;> omega
  rw [← h] at ht
  simp [zeros] at ht

theorem evalCut_one_left (a b l : Nat) (hl : b < l) (hlim : l < a+1+b) :
    evalCut (oneWord a b) l =
    (decide (a+1+b-l = 1) && ulam (oneWord (a-(a+1+b-l)) b)) := by
  let j := a+1+b-l
  have hj : j ≤ a := by dsimp [j]; omega
  have ht : (oneWord a b).take j = zeros j := by
    rw [oneWord, List.append_assoc, List.take_append_of_le_length (by simpa using hj)]
    simp [zeros, Nat.min_eq_left hj]
  have hd : (oneWord a b).drop j = oneWord (a-j) b := by
    rw [oneWord, List.append_assoc, List.drop_append_of_le_length (by simpa using hj)]
    simp [oneWord, zeros, List.append_assoc]
  simp only [evalCut, oneWord_len, if_pos hlim]
  change (decide ((oneWord a b).take j ≠ (oneWord a b).drop j) && 
    ulam ((oneWord a b).take j) && ulam ((oneWord a b).drop j)) = _
  rw [ht, hd, ulam_zeros]
  simp [zeros_ne_oneWord, j]

theorem evalCut_one_right (a b l : Nat) (hl : 0 < l) (hr : l ≤ b) :
    evalCut (oneWord a b) l =
    (decide (l = 1) && ulam (oneWord a (b-l))) := by
  let p := zeros a ++ [true]
  have hj : a+1+b-l = p.length+(b-l) := by simp [p]; omega
  have ht : (oneWord a b).take (a+1+b-l) = oneWord a (b-l) := by
    rw [hj, oneWord]
    change (p ++ zeros b).take (p.length+(b-l)) = p ++ zeros (b-l)
    rw [List.take_append]
    simp [zeros, Nat.min_eq_left (by omega : b-l ≤ b)]
  have hd : (oneWord a b).drop (a+1+b-l) = zeros l := by
    rw [hj, oneWord]
    change (p ++ zeros b).drop (p.length+(b-l)) = _
    rw [List.drop_append]
    simp [zeros, show b-(b-l)=l by omega]
  simp only [evalCut, oneWord_len, if_pos (by omega : l < a+1+b)]
  rw [ht, hd, ulam_zeros]
  have hn : oneWord a (b-l) ≠ zeros l := Ne.symm (zeros_ne_oneWord l a (b-l))
  simp [hn, Bool.and_comm]


theorem count_endpoints (p : Nat → Bool) (m : Nat) 
    (hi : ∀ j, 0 < j → j < m+1 → p j = false) :
    (List.range (m+2)).countP p =
      (if p 0 then 1 else 0) + (if p (m+1) then 1 else 0) := by
  have hr : List.range (m+2) = (0 :: (List.range m).map Nat.succ) ++ [m+1] := by
    rw [List.range_succ, List.range_succ_eq_map]
  have hm : ((List.range m).map Nat.succ).countP p = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    simp [hi (j+1) (by omega) (by omega)]
  simp only [hr, List.countP_append, List.countP_cons, List.countP_nil, hm, Nat.zero_add]

def rightValue (a b : Nat) : Bool := (0 < b) && ulam (oneWord a (b-1))
def leftValue (a b : Nat) : Bool := (0 < a) && ulam (oneWord (a-1) b)

theorem oneRule (a b : Nat) (h : 2 ≤ a+b) :
    ulam (oneWord a b) = Bool.xor (leftValue a b) (rightValue a b) := by
  let p := fun j => evalCut (oneWord a b) (j+1)
  have hleft : p (a+b-1) = leftValue a b := by
    dsimp [p]
    rw [show a+b-1+1 = a+b by omega]
    by_cases ha : 0 < a
    · rw [evalCut_one_left a b (a+b) (by omega) (by omega)]
      simp [leftValue, ha, show a+1+b-(a+b) = 1 by omega]
    · have hb : 2 ≤ b := by omega
      rw [evalCut_one_right a b (a+b) (by omega) (by omega)]
      simp [leftValue, ha, show a+b ≠ 1 by omega]
  have hright : p 0 = rightValue a b := by
    dsimp [p]
    by_cases hb : 0 < b
    · rw [evalCut_one_right a b 1 (by decide) (by omega)]
      simp [rightValue, hb]
    · rw [evalCut_one_left a b 1 (by omega) (by omega)]
      simp [rightValue, hb, show a+1+b-1 ≠ 1 by omega]
  have hmid : ∀ j, 0 < j → j < a+b-1 → p j = false := by
    intro j hj hj'
    dsimp [p]
    by_cases hcase : j+1 ≤ b
    · rw [evalCut_one_right a b (j+1) (by omega) hcase]
      simp [show j+1 ≠ 1 by omega]
    · rw [evalCut_one_left a b (j+1) (by omega) (by omega)]
      simp [show a+1+b-(j+1) ≠ 1 by omega]
  rw [ulam_rule, oneWord_len, if_neg (by omega : a+1+b ≠ 1)]
  have hr : a+1+b-1 = a+b-2+2 := by omega
  rw [hr]
  change ((List.range (a+b-2+2)).countP p == 1) = _
  rw [count_endpoints p (a+b-2) (by
    intro j hj hj'
    exact hmid j hj (by omega)), show a+b-2+1=a+b-1 by omega, hright, hleft]
  cases leftValue a b <;> cases rightValue a b <;> rfl

@[simp] theorem ulam_singleton (b : Bool) : ulam [b] = true := by
  rw [ulam_rule]; rfl

theorem leftBoundary (a : Nat) : ulam (oneWord a 0) = true := by
  induction a with
  | zero => simp [oneWord, zeros]
  | succ a ih =>
    cases a with
    | zero => rw [ulam_rule]; simp [oneWord, zeros, evalCut, List.range_succ]
    | succ a =>
      rw [oneRule (a+1+1) 0 (by omega)]
      simp [leftValue, rightValue, ih]

theorem rightBoundary (b : Nat) : ulam (oneWord 0 b) = true := by
  induction b with
  | zero => simp [oneWord, zeros]
  | succ b ih =>
    cases b with
    | zero => rw [ulam_rule]; simp [oneWord, zeros, evalCut, List.range_succ]
    | succ b =>
      rw [oneRule 0 (b+1+1) (by omega)]
      simp [leftValue, rightValue, ih]

theorem literal_single_one_disjoint (a b : Nat) :
    ulam (oneWord a b) = noCarry a b := by
  apply criterion_of_pascal (fun i j => ulam (oneWord i j)) leftBoundary rightBoundary
  intro i j
  rw [oneRule (i+1) (j+1) (by omega)]
  simp [leftValue, rightValue]

#print axioms literal_single_one_disjoint

def bitsNat : Bits n → Nat
  | .nil => 0
  | .cons b rest => 2*bitsNat rest+b.toNat

theorem noCarry_bits (n : Nat) (xs ys : Bits n) :
    noCarry (bitsNat xs) (bitsNat ys) = disj xs ys := by
  induction n with
  | zero => cases xs; cases ys; rfl
  | succ n ih =>
    cases xs with
    | cons r xs =>
      cases ys with
      | cons s ys =>
        simp only [bitsNat, disj, noCarry_digits, ih]

theorem literal_hankel_trivial_kernel (n : Nat) (f : Bits n → Int)
    (h : ∀ xs : Bits n, weightedSum n (fun ys =>
      if ulam (oneWord (bitsNat xs) (bitsNat ys)) then f ys else 0) = 0) :
    ∀ ys, f ys = 0 := by
  apply disjointness_matrix_trivial_kernel n f
  intro xs
  simpa only [literal_single_one_disjoint, noCarry_bits] using h xs

#print axioms literal_hankel_trivial_kernel
theorem bitsNat_bound (n : Nat) (xs : Bits n) : bitsNat xs < 2^n := by
  induction n with
  | zero => cases xs; decide
  | succ n ih =>
    cases xs with
    | cons b xs =>
      have hb := ih xs
      rw [Nat.pow_succ]
      cases b <;> simp [bitsNat, Bool.toNat] <;> omega

theorem bitsNat_surjective (n a : Nat) (ha : a < 2^n) :
    ∃ xs : Bits n, bitsNat xs = a := by
  induction n generalizing a with
  | zero =>
    exact ⟨.nil, by change 0=a; simp at ha; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at ha
    obtain ⟨xs,hx⟩ := ih (a/2) (by omega)
    by_cases hb : a%2=0
    · refine ⟨.cons false xs, ?_⟩
      simp [bitsNat, hx, Bool.toNat]
      omega
    · refine ⟨.cons true xs, ?_⟩
      simp [bitsNat, hx, Bool.toNat]
      omega

theorem bitsNat_injective (n : Nat) (xs ys : Bits n)
    (h : bitsNat xs = bitsNat ys) : xs = ys := by
  induction n with
  | zero => cases xs; cases ys; rfl
  | succ n ih =>
    cases xs with
    | cons a xs =>
      cases ys with
      | cons b ys =>
        cases a <;> cases b <;> simp [bitsNat, Bool.toNat] at h
        · have he := ih xs ys (by omega)
          rw [he]
        · omega
        · omega
        · have he := ih xs ys (by omega)
          rw [he]

#print axioms bitsNat_surjective
#print axioms bitsNat_injective

end UlamStructure
