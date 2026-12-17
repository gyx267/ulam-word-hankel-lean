import RawPartition
import SparseDigitAbstract

/-! The abstract three tallies count raw-cut events exactly at every index. -/
namespace UlamTwoLiteral
open SparseMod3Abstract

def tagR (c _ : Nat) : Bool := decide (c=1)
def tagA (c d : Nat) : Bool := decide (c=1 ∧ d=0)
def tagB (c d : Nat) : Bool := decide (c=0 ∧ d=1)

theorem event_add (n : Nat) (p q s : Nat→Nat→Bool)
    (ht : ∀ c d, asNat (s c d) = asNat (p c d) + asNat (q c d)) :
    event n s = event n p + event n q := by
  unfold event
  induction tuples n with
  | nil => rfl
  | cons t l ih =>
    simp only [List.countP_cons]
    rw [ih]
    have hh := ht (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2)
    unfold asNat at hh
    omega

theorem event_false (n : Nat) : event n (fun _ _ => false) = 0 := by simp [event]
theorem eventPrev_false (n : Nat) : eventPrev n (fun _ _ => false) = 0 := by simp [eventPrev, event_false]

private theorem r_sum (n : Nat) : event n (fun c d => tagR (c+d) (2*d)) =
    event n tagA + event n tagB := by
  apply event_add
  intro c d
  unfold asNat tagR tagA tagB
  simp only [decide_eq_true_eq]
  by_cases h : c+d=1
  · rcases (show (c=1 ∧ d=0) ∨ (c=0 ∧ d=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · simp only [if_neg h, if_neg (show ¬ (c=1 ∧ d=0) by omega), if_neg (show ¬ (c=0 ∧ d=1) by omega)]

private theorem r_diag : (fun (c _d : Nat) => tagR c c) = tagR := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem r_rightzero : (fun (c _d : Nat) => tagR c 0) = tagR := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem r_double : (fun (c d : Nat) => tagR (2*c) (c+d)) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem r_leftzero : (fun (c _d : Nat) => tagR 0 c) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem a_band : (fun (c d : Nat) => tagA (c+d) (2*d)) = tagA := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem a_diag : (fun (c _d : Nat) => tagA c c) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem a_rightzero : (fun (c _d : Nat) => tagA c 0) = tagR := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem a_double : (fun (c d : Nat) => tagA (2*c) (c+d)) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem a_leftzero : (fun (c _d : Nat) => tagA 0 c) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem b_band : (fun (c d : Nat) => tagB (c+d) (2*d)) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem b_diag : (fun (c _d : Nat) => tagB c c) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem b_rightzero : (fun (c _d : Nat) => tagB c 0) = (fun (_c _d : Nat) => false) := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem b_double : (fun (c d : Nat) => tagB (2*c) (c+d)) = tagB := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

private theorem b_leftzero : (fun (c _d : Nat) => tagB 0 c) = tagR := by
  funext c d
  apply Bool.eq_iff_iff.mpr
  simp [tagR, tagA, tagB] <;> omega

theorem r_even (j : Nat) : event (2*j) tagR = event j tagA + event j tagB + 3*eventPrev j tagR := by
  rw [event_even, r_sum, r_diag, r_rightzero]
  omega

theorem a_even (j : Nat) : event (2*j) tagA = event j tagA + eventPrev j tagR := by
  rw [event_even, a_band, a_diag, a_rightzero, eventPrev_false]
  omega

theorem b_even (j : Nat) : event (2*j) tagB = 0 := by
  rw [event_even, b_band, b_diag, b_rightzero, event_false, eventPrev_false]

theorem r_odd (j : Nat) : event (2*j+1) tagR = 2*event j tagR := by
  rw [event_odd,r_double,r_leftzero,event_false,eventPrev_false]
  omega

theorem a_odd (j : Nat) : event (2*j+1) tagA = 2*event j tagA := by
  rw [event_odd,a_double,a_leftzero,event_false,eventPrev_false]
  omega

theorem b_odd (j : Nat) : event (2*j+1) tagB = 3*event j tagB + eventPrev j tagR := by
  rw [event_odd,b_double,b_leftzero]
  omega

theorem prev_r_even (j : Nat) : eventPrev (2*j) tagR = 2*eventPrev j tagR := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [eventPrev, if_neg (show 2*(j+1)≠0 by omega), if_neg (show j+1≠0 by omega),
      show 2*(j+1)-1=2*j+1 by omega, show j+1-1=j by omega, r_odd]

theorem prev_r_odd (j : Nat) :
    eventPrev (2*j+1) tagR = event j tagA + event j tagB + 3*eventPrev j tagR := by
  simp only [eventPrev, if_neg (show 2*j+1≠0 by omega), show 2*j+1-1=2*j by omega]
  rw [r_even]
  rfl

def rawState (n : Nat) : Counts :=
  ⟨event n tagR,event n tagA,event n tagB,eventPrev n tagR⟩

theorem rawState_zero : rawState 0 = init := by decide

theorem rawState_even (j : Nat) : rawState (2*j) = ev (rawState j) := by
  simp only [rawState, ev, r_even, a_even, b_even, prev_r_even,
    Int.ofNat_add, Int.ofNat_mul]
  rfl

theorem rawState_odd (j : Nat) : rawState (2*j+1) = od (rawState j) := by
  simp only [rawState, ev, od, r_odd, a_odd, b_odd, prev_r_odd,
    Int.ofNat_add, Int.ofNat_mul]
  rfl

/-- All four integer entries of the abstract recurrence are certified tallies
of the raw literal middle-cut data (before equality/endpoint corrections). -/
theorem rawState_eq_digit (n : Nat) : rawState n = digit n := by
  by_cases h₀ : n=0
  · rw [h₀, rawState_zero, digit_zero]
  · let j := n/2
    have hj : j<n := by dsimp [j]; omega
    by_cases he : n%2=0
    · have hn : n=2*j := by dsimp [j]; omega
      rw [hn, rawState_even, digit_even, rawState_eq_digit j]
    · have hn : n=2*j+1 := by dsimp [j]; omega
      rw [hn, rawState_odd, digit_odd, rawState_eq_digit j]
termination_by n
decreasing_by all_goals omega

theorem R_eq_raw (n : Nat) : R n = (event n tagR : Int) := by
  unfold R
  rw [← rawState_eq_digit n]
  rfl

theorem A_eq_raw (n : Nat) : A n = (event n tagA : Int) := by
  unfold A
  rw [← rawState_eq_digit n]
  rfl

theorem B_eq_raw (n : Nat) : B n = (event n tagB : Int) := by
  unfold B
  rw [← rawState_eq_digit n]
  rfl

#print axioms rawState_eq_digit
#print axioms R_eq_raw

end UlamTwoLiteral

