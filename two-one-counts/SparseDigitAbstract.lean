import Std

/-!
Private algebraic formalization of the abstract digit recurrence in
Sparse-Mod3.md, Appendix II. This module does not define binary Ulam words
or prove that the recurrence counts them.
-/

namespace SparseMod3Abstract

structure Counts where
  r : Int
  a : Int
  b : Int
  p : Int
  deriving DecidableEq, Repr

def init : Counts := ⟨1, 1, 0, 0⟩
def ev (s : Counts) : Counts := ⟨s.a + s.b + 3*s.p, s.a + s.p, 0, 2*s.p⟩
def od (s : Counts) : Counts := ⟨2*s.r, 2*s.a, 3*s.b+s.p, (ev s).r⟩

/-- Four integer entries, with the index halved at each call. -/
def digit (n : Nat) : Counts :=
  if n = 0 then init
  else if n % 2 = 0 then ev (digit (n / 2)) else od (digit (n / 2))
termination_by n
decreasing_by all_goals omega

theorem digit_zero : digit 0 = init := by
  rw [digit]
  simp

theorem digit_even (n : Nat) : digit (2*n) = ev (digit n) := by
  by_cases hn : n = 0
  · subst n
    simp [digit_zero, init, ev]
  · have hn' : 2*n ≠ 0 := by omega
    have hm : 2*n % 2 = 0 := by omega
    have hd : 2*n / 2 = n := by omega
    rw [digit]
    simp only [hn', hm, hd, if_false, if_true]

theorem digit_odd (n : Nat) : digit (2*n+1) = od (digit n) := by
  have hn : 2*n+1 ≠ 0 := by omega
  have hm : (2*n+1)%2 ≠ 0 := by omega
  have hd : (2*n+1)/2=n := by omega
  rw [digit]
  simp only [hn, hm, hd, if_false]

abbrev R (n : Nat) : Int := (digit n).r
abbrev A (n : Nat) : Int := (digit n).a
abbrev B (n : Nat) : Int := (digit n).b
abbrev Prev (n : Nat) : Int := (digit n).p

theorem previous_step (n : Nat) : Prev (n+1) = R n := by
  by_cases h : n % 2 = 0
  · have h' : n = 2*(n/2) := by omega
    rw [h']
    simp only [Prev, R, digit_odd, digit_even, od]
  · let j := n/2
    have h' : n = 2*j+1 := by dsimp [j]; omega
    rw [h']
    have h'' : 2*j+1+1 = 2*(j+1) := by omega
    simp only [h'', Prev, R, digit_even, digit_odd, ev, od]
    change 2*Prev (j+1) = 2*R j
    rw [previous_step j]
termination_by n
decreasing_by omega

def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixSum f n + f n

@[simp] theorem prefixSum_zero (f : Nat→Int) : prefixSum f 0 = 0 := rfl
@[simp] theorem prefixSum_next (f : Nat→Int) (n : Nat) :
    prefixSum f (n+1) = prefixSum f n + f n := rfl

theorem sum_pairs (f : Nat→Int) (n : Nat) :
    prefixSum f (2*n) = prefixSum (fun j => f (2*j) + f (2*j+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2*(n+1)=2*n+1+1 := by omega
    rw [h]
    simp only [prefixSum_next, ih]
    omega

theorem sum_add (f g : Nat→Int) (n : Nat) :
    prefixSum (fun j => f j + g j) n = prefixSum f n + prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum_next, ih]; omega

theorem sum_mul (c : Int) (f : Nat→Int) (n : Nat) :
    prefixSum (fun j => c * f j) n = c * prefixSum f n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [prefixSum_next, ih, Int.mul_add]

theorem sum_previous (n : Nat) : prefixSum Prev (n+1) = prefixSum R n := by
  induction n with
  | zero => simp [Prev, digit_zero, init]
  | succ n ih =>
    change prefixSum Prev (n+1) + Prev (n+1) = prefixSum R n + R n
    rw [ih, previous_step]

def two (k : Nat) : Int := 2^k

theorem two_zero : two 0 = 1 := rfl

theorem two_next (k : Nat) : two (k+1) = 2 * two k := by
  simp [two, Int.pow_succ, Int.mul_comm]

def cutoff (k : Nat) : Nat := 2^k

theorem cutoff_zero : cutoff 0 = 1 := rfl

theorem cutoff_next (k : Nat) : cutoff (k+1) = 2 * cutoff k := by
  simp [cutoff, Nat.pow_succ, Nat.mul_comm]

theorem cutoff_pos (k : Nat) : 0 < cutoff k := by
  induction k with
  | zero => decide
  | succ k ih => rw [cutoff_next]; omega

theorem dyadic_last (k : Nat) : R (cutoff k - 1) = two k := by
  induction k with
  | zero => simp [R, two_zero, cutoff_zero, digit_zero, init]
  | succ k ih =>
    have hp := cutoff_pos k
    rw [cutoff_next, show 2*cutoff k - 1 = 2*(cutoff k - 1)+1 by omega]
    simp only [R, digit_odd, od]
    change 2 * R (cutoff k - 1) = two (k+1)
    rw [ih, two_next]

def P (k : Nat) : Int := prefixSum R (cutoff k)
def Q (k : Nat) : Int := prefixSum (fun j => A j + B j) (cutoff k)

theorem sum_prev_cutoff (k : Nat) : prefixSum Prev (cutoff k) = P k - two k := by
  have hp := cutoff_pos k
  have hs : cutoff k - 1 + 1 = cutoff k := by omega
  have h₁ := sum_previous (cutoff k - 1)
  have h₂ := prefixSum_next R (cutoff k - 1)
  rw [hs] at h₁ h₂
  rw [dyadic_last] at h₂
  unfold P
  omega

theorem R_pair (n : Nat) :
    R (2*n) + R (2*n+1) = 2 * R n + (A n + B n) + 3 * Prev n := by
  simp only [R, A, B, Prev, digit_even, digit_odd, ev, od]
  omega

theorem AB_pair (n : Nat) :
    (A (2*n) + B (2*n)) + (A (2*n+1) + B (2*n+1)) =
      3 * (A n + B n) + 2 * Prev n := by
  simp only [R, A, B, Prev, digit_even, digit_odd, ev, od]
  omega

theorem P_next (k : Nat) : P (k+1) = 5*P k + Q k - 3*two k := by
  unfold P Q
  rw [cutoff_next, sum_pairs]
  simp only [R_pair, sum_add, sum_mul]
  have h := sum_prev_cutoff k
  unfold P at h
  omega

theorem Q_next (k : Nat) : Q (k+1) = 2*P k + 3*Q k - 2*two k := by
  unfold Q
  rw [cutoff_next, sum_pairs]
  simp only [AB_pair, sum_add, sum_mul]
  have h := sum_prev_cutoff k
  omega

theorem P_two_step (k : Nat) :
    P (k+2) = 8*P (k+1) - 13*P k + two k := by
  have h₁ := P_next k
  have h₂ := Q_next k
  have h₃ := P_next (k+1)
  change P (k+2) = 5*P (k+1) + Q (k+1) - 3*two (k+1) at h₃
  have h₄ := two_next k
  omega

/-- Integral form of the difference-of-powers expression in Q(√3). -/
def H : Nat → Int
  | 0 => 0
  | 1 => 1
  | k+2 => 8*H (k+1) - 13*H k

theorem H_two_step (k : Nat) : H (k+2) = 8*H (k+1) - 13*H k := rfl

theorem P_closed (k : Nat) : P k = two k + H k := by
  suffices hh : P k = two k + H k ∧ P (k+1) = two (k+1) + H (k+1) by exact hh.1
  induction k with
  | zero =>
    have hu : digit 1 = od init := by simpa [digit_zero] using digit_odd 0
    simp [P, cutoff, two, H, R, hu, digit_zero, init, od]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change P (k+2) = two (k+2) + H (k+2)
    have h₁ := P_two_step k
    have h₂ := H_two_step k
    have h₃ := two_next k
    have h₄ := two_next (k+1)
    change two (k+2) = 2*two (k+1) at h₄
    omega

/-- Coefficients of (4 + √3)^k in the basis (1, √3), all over integers. -/
def quadPow : Nat → Int × Int
  | 0 => (1, 0)
  | k+1 => (4*(quadPow k).1 + 3*(quadPow k).2, (quadPow k).1 + 4*(quadPow k).2)

theorem quad_snd_two_step (k : Nat) :
    (quadPow (k+2)).2 = 8*(quadPow (k+1)).2 - 13*(quadPow k).2 := by
  change ((quadPow (k+1)).1 + 4*(quadPow (k+1)).2) = _
  change 4*(quadPow k).1 + 3*(quadPow k).2 +
            4*((quadPow k).1 + 4*(quadPow k).2) =
         8*((quadPow k).1 + 4*(quadPow k).2) - 13*(quadPow k).2
  omega

theorem quad_closed (k : Nat) : H k = (quadPow k).2 := by
  suffices hh : H k = (quadPow k).2 ∧ H (k+1) = (quadPow (k+1)).2 by exact hh.1
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change H (k+2) = (quadPow (k+2)).2
    have h₁ := H_two_step k
    have h₂ := quad_snd_two_step k
    omega

theorem P_closed_quadratic (k : Nat) : P k = two k + (quadPow k).2 := by
  rw [P_closed, quad_closed]

#print axioms digit_even
#print axioms digit_odd
#print axioms previous_step
#print axioms P_closed_quadratic

end SparseMod3Abstract

