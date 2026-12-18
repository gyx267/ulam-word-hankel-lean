import Growth

/-! Minimal copy of the literal complementation lemmas from ComplementResidues.lean.
    Namespace renamed to avoid duplicating identifiers in a full project. -/
namespace AltLiteralComplement
open UlamGrowth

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

end AltLiteralComplement
