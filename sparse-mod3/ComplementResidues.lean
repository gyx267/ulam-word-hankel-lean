import CenterResidues

/-! Complementation preserves literal acceptance and flips centered residues. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure SparseMod3Abstract

def compl (w : Word) : Word := w.map (!·)

@[simp] theorem compl_len (w : Word) : (compl w).length=w.length := by simp [compl]

theorem compl_involution (w : Word) : compl (compl w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (!(!b)) :: compl (compl w)=b::w
    rw [Bool.not_not, ih]

theorem compl_eq_iff (a b : Word) : compl a=compl b ↔ a=b := by
  constructor
  · intro h
    have := congrArg compl h
    simpa only [compl_involution] using this
  · rintro rfl
    rfl

theorem compl_ne_iff (a b : Word) : compl a≠compl b ↔ a≠b := not_congr (compl_eq_iff a b)

theorem compl_take (w : Word) (j : Nat) :
    (compl w).take j=compl (w.take j) := by simp [compl,List.map_take]

theorem compl_drop (w : Word) (j : Nat) :
    (compl w).drop j=compl (w.drop j) := by simp [compl,List.map_drop]

theorem ulam_compl (w : Word) : ulam (compl w)=ulam w := by
  rw [ulam_rule (compl w),ulam_rule w,compl_len]
  by_cases he : w.length=1
  · simp [he]
  · simp only [if_neg he]
    have hc : (List.range (w.length-1)).countP (fun i => evalCut (compl w) (i+1)) =
        (List.range (w.length-1)).countP (fun i => evalCut w (i+1)) := by
      apply List.countP_congr
      intro i hi
      have hl := List.mem_range.mp hi
      have hl' : i+1<w.length := by omega
      have ht : (w.take (w.length-(i+1))).length<w.length := by simp; omega
      have hd : (w.drop (w.length-(i+1))).length<w.length := by simp; omega
      simp only [evalCut,compl_len,if_pos hl',compl_take,compl_drop,compl_ne_iff,
        ulam_compl (w.take (w.length-(i+1))),ulam_compl (w.drop (w.length-(i+1)))]
    rw [hc]
termination_by w.length
decreasing_by all_goals assumption

theorem compl_weight (w : Word) :
    (compl w).count true+w.count true=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [compl] at ih ⊢ <;> omega

theorem bitsVal_compl (w : Word) :
    bitsVal (compl w) + bitsVal w=2^w.length-1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hp : 0<2^w.length := Nat.pow_pos (by decide)
    cases b <;> simp [compl,bitsVal,Nat.pow_succ'] at ih ⊢ <;> omega

/-- Centered residue is represented by one of 0, 1 and 2. -/
def code (w : Word) : Nat := (bitsVal w%3 + 3 - center w.length)%3

theorem code_bound (w : Word) : code w<3 := by unfold code; omega

theorem code_eq_zero (w : Word) : code w=0 ↔ isCentered w := by
  unfold code isCentered center
  by_cases h : w.length%2=0 <;> simp only [h,if_true,if_false] <;> omega

theorem code_compl_sum (w : Word) : (code (compl w)+code w)%3=0 := by
  have h := bitsVal_compl w
  have hp := two_mod_three w.length
  have hpos : 0<2^w.length := Nat.pow_pos (by decide)
  unfold code center
  rw [compl_len]
  by_cases he : w.length%2=0 <;> simp only [he,if_true,if_false] at hp ⊢ <;> omega

def inverseCode (r : Nat) : Nat := if r=0 then 0 else 3-r

theorem compl_code_iff (w : Word) (r : Nat) (hr : r<3) :
    code (compl w)=r ↔ code w=inverseCode r := by
  have hSum := code_compl_sum w
  have hw := code_bound w
  have hc := code_bound (compl w)
  unfold inverseCode
  by_cases hr₀ : r=0 <;> simp only [hr₀,if_true,if_false] <;> omega

theorem compl_isCentered (w : Word) : isCentered (compl w) ↔ isCentered w := by
  rw [←code_eq_zero,←code_eq_zero, compl_code_iff _ _ (by decide)]
  rfl

#print axioms ulam_compl
#print axioms compl_code_iff

end UlamTwoLiteral

