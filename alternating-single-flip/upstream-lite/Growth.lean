import Std

namespace UlamGrowth
abbrev Word := List Bool

def ulam (w : Word) : Bool :=
  if w.length = 1 then true else
  ((List.range (w.length - 1)).filter (fun k =>
    if h : k+1 < w.length then
      let j := w.length-(k+1)
      let a := w.take j
      let b := w.drop j
      decide (a ≠ b) && ulam a && ulam b
    else false)).length == 1
termination_by w.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop]
    omega

def evalCut (w : Word) (l : Nat) : Bool :=
  if l < w.length then
    let j := w.length-l
    decide (w.take j ≠ w.drop j) && ulam (w.take j) && ulam (w.drop j)
  else false

theorem ulam_rule (w : Word) : ulam w =
    if w.length = 1 then true
    else ((List.range (w.length-1)).countP (fun k => evalCut w (k+1))) == 1 := by
  rw [ulam]
  simp only [evalCut,List.countP_eq_length_filter, dite_eq_ite]

def ValidCut (w : Word) (j : Nat) : Prop :=
  0 < j ∧ j < w.length ∧ w.take j ≠ w.drop j ∧
    ulam (w.take j) = true ∧ ulam (w.drop j) = true

theorem ulam_split {w : Word} (hw : 1 < w.length) (hu : ulam w = true) :
    ∃ j, ValidCut w j := by
  rw [ulam_rule] at hu
  simp only [if_neg (by omega : w.length ≠ 1), beq_iff_eq, List.countP_eq_length_filter] at hu
  generalize he : (List.range (w.length-1)).filter (fun k => evalCut w (k+1)) = l at hu
  cases l with
  | nil => simp at hu
  | cons k ks =>
    have hm : k ∈ (List.range (w.length-1)).filter (fun i => evalCut w (i+1)) := by rw [he]; simp
    have hk := List.mem_range.mp (List.mem_filter.mp hm).1
    have hb := (List.mem_filter.mp hm).2
    simp only [evalCut,if_pos (by omega : k+1 < w.length),Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨w.length-(k+1), by omega, by omega, hb.1.1, hb.1.2, hb.2⟩

end UlamGrowth
