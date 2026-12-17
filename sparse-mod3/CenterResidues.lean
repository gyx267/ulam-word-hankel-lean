import CompletedLiteralBridge

/-! Exact mod-3 center counts for the literal weight-two layer. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure SparseMod3Abstract

/-- Big-endian binary value, with leading zeroes kept in the word length. -/
def bitsVal : Word → Nat
  | [] => 0
  | b::w => b.toNat*2^w.length + bitsVal w

theorem bitsVal_append (u v : Word) :
    bitsVal (u++v) = bitsVal u * 2^v.length + bitsVal v := by
  induction u with
  | nil => simp [bitsVal]
  | cons b u ih =>
    simp [bitsVal,ih,List.length_append,Nat.pow_add,Nat.mul_assoc,Nat.add_mul,Nat.add_assoc]

@[simp] theorem bitsVal_zeros (n : Nat) : bitsVal (zeros n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bitsVal (false::zeros n)=0
    simp [bitsVal,ih]

theorem bitsVal_one (a b : Nat) : bitsVal (oneWord a b)=2^b := by
  simp [oneWord,bitsVal_append,bitsVal]

theorem bitsVal_two (x y z : Nat) : bitsVal (twoWord x y z)=(2^(y+1)+1)*2^z := by
  simp [twoWord,bitsVal_append,bitsVal,Nat.pow_succ]
  rw [show y+(z+1)=(y+1)+z by omega,Nat.pow_add,Nat.pow_succ,Nat.add_mul,Nat.one_mul]

theorem two_mod_three (n : Nat) : (2^n)%3 = if n%2=0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases hn : n%2=0
    · simp [hn,show (n+1)%2≠0 by omega]
    · simp [hn,show (n+1)%2=0 by omega]

/-- The unique fixed class of r ↦ (2^n−1)−r modulo 3. -/
def center (n : Nat) : Nat := if n%2=0 then 0 else 2

def isCentered (w : Word) : Prop := bitsVal w%3=center w.length
instance (w : Word) : Decidable (isCentered w) := inferInstanceAs (Decidable (_=_))

theorem two_val_mod_three (x y z : Nat) :
    bitsVal (twoWord x y z)%3 = if y%2=0 then 0 else if z%2=0 then 2 else 1 := by
  rw [bitsVal_two,Nat.mul_mod (2^(y+1)+1) (2^z) 3,Nat.add_mod (2^(y+1)) 1 3,
    two_mod_three (y+1),two_mod_three z]
  by_cases hy : y%2=0
  · simp [hy,show (y+1)%2≠0 by omega]
  · by_cases hz : z%2=0 <;> simp [hy,hz,show (y+1)%2=0 by omega]

theorem two_center_iff (x y z : Nat) (hu : ulam (twoWord x y z)=true) :
    isCentered (twoWord x y z) ↔ (x+z)%2=0 := by
  rw [isCentered,two_val_mod_three,twoWord_len]
  unfold center
  by_cases hs : (x+z)%2=0
  · obtain ⟨k,hk,hy,_⟩ := (even_outer_classification x y z hs).mp hu
    have hey := specialGap_even y ⟨k,hk,hy⟩
    simp [hs,hey,show (x+y+z+2)%2=0 by omega]
  · by_cases hy : y%2=0
    · simp [hs,hy,show (x+y+z+2)%2≠0 by omega,show (x+y+z)%2≠0 by omega]
    · by_cases hz : z%2=0 <;> simp [hs,hy,hz,show (x+y+z+2)%2=0 by omega]

theorem one_never_center (a b : Nat) (hu : ulam (oneWord a b)=true) :
    ¬ isCentered (oneWord a b) := by
  rw [isCentered,bitsVal_one,two_mod_three,oneWord_len]
  unfold center
  by_cases hl : (a+1+b)%2=0
  · by_cases hb : b%2=0 <;> simp [hl,hb]
  · have hb : b%2=0 := by
      by_cases hb : b%2=0
      · exact hb
      · let x := a/2
        let y := b/2
        have ha : a=2*x+1 := by dsimp [x]; omega
        have hb' : b=2*y+1 := by dsimp [y]; omega
        rw [literal_single_one_disjoint,ha,hb',digits11] at hu
        contradiction
    simp [hl,hb]

def centeredTwo (n : Nat) : Nat :=
  if 2≤n then (tuples (n-2)).countP (fun t => ulam (render t) && decide (isCentered (render t)))
  else 0

theorem two_center_congr (t : Triple) :
    (ulam (render t) && decide (isCentered (render t))) =
       (ulam (render t) && decide ((t.1+t.2.2)%2=0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨hu,hc⟩
    exact ⟨hu,(two_center_iff _ _ _ hu).mp hc⟩
  · rintro ⟨hu,hc⟩
    exact ⟨hu,(two_center_iff _ _ _ hu).mpr hc⟩

theorem centeredTwo_odd (n : Nat) (hn : n%2=1) : centeredTwo n=0 := by
  by_cases hl : 2≤n
  · unfold centeredTwo
    rw [if_pos hl]
    apply List.countP_eq_zero.mpr
    intro t ht h
    have hT := (tuples_mem _ _).mp ht
    rw [two_center_congr] at h
    rcases t with ⟨x,y,z⟩
    change x+y+z=n-2 at hT
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨k,hk,hy,_⟩ := (even_outer_classification x y z h.2).mp h.1
    have hY := specialGap_even y ⟨k,hk,hy⟩
    have hS := h.2
    change (x+z)%2=0 at hS
    omega
  · simp [centeredTwo,hl]

theorem centeredTwo_even_eq_E (m : Nat) (hm : 3≤m) :
    (centeredTwo (2*m):Int)=E m := by
  have h : centeredTwo (2*m)=evenOuterCount m := by
    unfold centeredTwo evenOuterCount
    rw [if_pos (show 2≤2*m by omega)]
    apply List.countP_congr
    intro t _
    rw [two_center_congr]
  rw [h,even_outer_count_exact _ hm]

theorem centeredTwo_le_literal (n : Nat) : centeredTwo n ≤ literalCount n := by
  unfold centeredTwo literalCount
  split
  · apply List.countP_mono_left
    intro t _ h
    exact (Bool.and_eq_true_iff.mp h).1
  · omega

theorem centeredTwo_at_width (k : Nat) (hk : 2≤k) :
    (centeredTwo (2*width k):Int)=two k-1 := by
  have hp := width_ge_four k hk
  have ht : width k=upper (width k) :=
    (upper_is_power _ (by omega)).mpr ⟨k,hk,rfl⟩
  rw [centeredTwo_even_eq_E _ (by omega),E,if_pos ht]
  change ((cutoff k:Int)-1)=two k-1
  rw [cutoff_cast]

theorem centeredTwo_before_width (k : Nat) (hk : 2≤k) :
    (centeredTwo (2*width k-2):Int)=two (k-1) := by
  have hp := width_ge_four k hk
  let m := width k-1
  have he : m+1=upper m :=
    (upper_next_is_power _ (by dsimp [m]; omega)).mpr ⟨k,hk,by dsimp [m]; omega⟩
  have hne : m≠upper m := by omega
  rw [show 2*width k-2=2*m by dsimp [m]; omega,
    centeredTwo_even_eq_E _ (by dsimp [m]; omega),E,if_neg hne,if_pos he]
  have hlevel : level m=k-1 := level_below_top k hk
  rw [hlevel]

theorem centeredTwo_other_lengths (n : Nat)
    (h : ∀ k, 2≤k → n≠2*width k ∧ n≠2*width k-2) : centeredTwo n=0 := by
  rcases parity_forms n with ⟨m,rfl|rfl⟩
  · by_cases hbig : 3≤m
    · have ht : (centeredTwo (2*m):Int)=E m := centeredTwo_even_eq_E _ hbig
      have htop : m≠upper m := by
        intro he
        obtain ⟨k,hk,hk'⟩ := (upper_is_power m hbig).mp he
        exact (h k hk).1 (by omega)
      have hnear : m+1≠upper m := by
        intro he
        obtain ⟨k,hk,hk'⟩ := (upper_next_is_power m hbig).mp he
        exact (h k hk).2 (by omega)
      rw [E,if_neg htop,if_neg hnear] at ht
      omega
    · have hsmall : m=0 ∨ m=1 ∨ m=2 := by omega
      have ht := centeredTwo_le_literal (2*m)
      rcases hsmall with rfl|rfl|rfl
      · decide
      · change centeredTwo 2≤literalCount 2 at ht
        rw [literal_two_base] at ht
        change centeredTwo 2=0
        omega
      · change centeredTwo 4≤literalCount 4 at ht
        rw [literal_four_base] at ht
        change centeredTwo 4=0
        omega
  · exact centeredTwo_odd _ (by omega)

#print axioms two_center_iff
#print axioms one_never_center
#print axioms centeredTwo_at_width
#print axioms centeredTwo_before_width
#print axioms centeredTwo_other_lengths

end UlamTwoLiteral

