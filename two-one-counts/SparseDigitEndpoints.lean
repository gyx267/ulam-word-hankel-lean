import SparseDigitDyadic

/-! Length-level API and exact values at the two exceptional dyadic lengths.
These are values of the abstract recurrence, not an Ulam membership theorem. -/

namespace SparseMod3Abstract

def valueAtLength (n : Nat) : Int :=
  if n % 2 = 0 then EvenCount (n/2) else OddCount ((n+1)/2)

theorem valueAtEven (m : Nat) : valueAtLength (2*m) = EvenCount m := by
  unfold valueAtLength
  simp only [show 2*m%2=0 by omega, show 2*m/2=m by omega, if_true]

theorem valueAtOdd (m : Nat) : valueAtLength (2*m+1) = OddCount (m+1) := by
  unfold valueAtLength
  simp only [show (2*m+1)%2≠0 by omega, show (2*m+1+1)/2=m+1 by omega, if_false]

theorem sum_shift (f : Nat→Int) (n : Nat) :
    prefixSum f (n+1) = f 0 + prefixSum (fun j => f (j+1)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change prefixSum f (n+1)+f (n+1) = f 0 + (prefixSum (fun j => f (j+1)) n+f (n+1))
    rw [ih]
    omega

/-- Exact closed form for the sum of the arithmetic sequence from n=1
to n=2^(k+1), with no real arithmetic or approximate radicals. -/
theorem exact_cumulative (k : Nat) (hk : 1≤k) :
    prefixSum (fun j => valueAtLength (j+1)) (2^(k+1)) =
      4*(quadPow k).2 + ((k : Int)-4)*two k - (k : Int) + 5 := by
  change prefixSum (fun j => valueAtLength (j+1)) (cutoff (k+1)) = _
  rw [cutoff_next, sum_pairs]
  have he (j : Nat) : 2*j+1+1=2*(j+1) := by omega
  simp only [he, valueAtOdd, valueAtEven]
  rw [show cutoff k=(cutoff k-1)+1 by have := cutoff_pos k; omega]
  rw [sum_shift]
  have h₀ : OddCount 1 + EvenCount 1 = 0 := by decide
  simp only [h₀, Int.zero_add]
  exact cumulative_closed k hk

def signedDiff (j : Nat) : Int := A j + B j - Prev j

theorem signedDiff_odd (j : Nat) : signedDiff (2*j+1) = 2*signedDiff j - A j := by
  simp only [signedDiff, A, B, Prev, digit_odd, od, ev]
  omega

theorem R_even_restate (j : Nat) : R (2*j) = 4*Prev j + signedDiff j := by
  simp only [R, A, B, Prev, signedDiff, digit_even, ev]
  omega

theorem A_last (k : Nat) : A (cutoff k-1) = two k := by
  induction k with
  | zero => simp [A, two_zero, cutoff_zero, digit_zero, init]
  | succ k ih =>
    have hp := cutoff_pos k
    rw [cutoff_next, show 2*cutoff k-1=2*(cutoff k-1)+1 by omega]
    simp only [A, digit_odd, od]
    change 2*A (cutoff k-1) = two (k+1)
    rw [ih, two_next]

theorem diff_last (k : Nat) : 2*signedDiff (cutoff k-1) = (2-(k : Int))*two k := by
  induction k with
  | zero =>
    simp [cutoff_zero, two_zero, signedDiff, A, B, Prev, digit_zero, init]
  | succ k ih =>
    have hp := cutoff_pos k
    change 2*signedDiff (cutoff (k+1)-1) = (2-((k+1:Nat) : Int))*two (k+1)
    rw [cutoff_next, show 2*cutoff k-1=2*(cutoff k-1)+1 by omega,
      signedDiff_odd, A_last, two_next, Int.natCast_succ]
    rw [show 2-((k:Int)+1) = 1-(k:Int) by omega]
    rw [Int.mul_left_comm (1-(k:Int)) 2 (two k)]
    simp only [Int.sub_mul, Int.one_mul] at *
    omega

theorem R_last_even (k : Nat) (hk : 1≤k) :
    4*R (cutoff k-2) = two k*two k + ((k : Int)-1)*two k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      have hh : cutoff 1-2 = 0 := by decide
      simp [hh, R, digit_zero, init, two]
    · have hk' : 1≤k := by omega
      have hp := cutoff_ge_two k hk'
      change 4*R (cutoff (k+1)-2) = two (k+1)*two (k+1) + (((k+1:Nat) : Int)-1)*two (k+1)
      rw [cutoff_next, show 2*cutoff k-2=2*(cutoff k-1) by omega, R_even_restate]
      have hprev : Prev (cutoff k-1) = R (cutoff k-2) := by
        have hs : cutoff k-2+1=cutoff k-1 := by omega
        rw [← hs, previous_step]
      rw [hprev, two_next, Int.natCast_succ]
      rw [show (k : Int)+1-1 = (k : Int) by omega]
      have hsquare (l : Int) : (2*l)*(2*l)=4*(l*l) := by
        rw [Int.mul_assoc, Int.mul_left_comm l 2 l, ←Int.mul_assoc]
        rfl
      rw [hsquare, Int.mul_left_comm (k:Int) 2 (two k)]
      have hi := ih hk'
      have hd := diff_last k
      simp only [Int.sub_mul, Int.one_mul] at hi hd
      omega

theorem level_at_top (k : Nat) (hk : 1≤k) : level (cutoff k) = k-1 := by
  let d := k-1
  have hL := cutoff_pos d
  have he : d+1=k := by omega
  have he' : 2*cutoff d = cutoff k := by rw [←cutoff_next, he]
  have hh := band_level d (cutoff d-1) (by omega)
  rw [show cutoff d+1+(cutoff d-1)=cutoff k by omega] at hh
  exact hh

theorem level_below_top (k : Nat) (hk : 2≤k) : level (cutoff k-1) = k-1 := by
  let d := k-1
  have hL := cutoff_ge_two d (by omega)
  have he : d+1=k := by omega
  have he' : 2*cutoff d = cutoff k := by rw [←cutoff_next, he]
  have hh := band_level d (cutoff d-2) (by omega)
  rw [show cutoff d+1+(cutoff d-2)=cutoff k-1 by omega] at hh
  exact hh

theorem j_zero_at_top (m : Nat) (h : upper m ≤ m+1) : J m = 0 := by
  unfold J
  have hcong : prefixSum (fun _ : Nat => (0:Int)) (level m-1) =
      ((level m-1 : Nat):Int)*0 := sum_constant _ _
  -- Write both sides as a sum; every potential offset is at least two.
  have hz : prefixSum (fun _ : Nat => (0:Int)) (level m-1) = 0 := by
    simpa using hcong
  calc
    _ = prefixSum (fun _ : Nat => (0:Int)) (level m-1) := by
      apply sum_congr_below
      intro a _
      have ha := cutoff_ge_two (a+1) (by omega)
      simp only [show m+cutoff (a+1)≠upper m by omega, if_false]
    _ = 0 := hz

/-- Twice the formal count at n=2M, clearing the denominator in the closed form. -/
theorem exact_at_dyadic (k : Nat) (hk : 2≤k) :
    2*valueAtLength (2*cutoff k) =
      two k*two k + ((k : Int)-1)*two k - 2 := by
  have h3 : 3≤cutoff k := by
    have hp := cutoff_ge_two (k-1) (by omega)
    have he : k-1+1=k := by omega
    have h := cutoff_next (k-1)
    rw [he] at h
    omega
  have ht : upper (cutoff k) = cutoff k := by
    unfold upper
    rw [level_at_top k (by omega), show k-1+1=k by omega]
  have hj := j_zero_at_top (cutoff k) (by omega)
  have h := R_last_even k (by omega)
  rw [valueAtEven]
  simp only [EvenCount, OddCount, I, E, if_neg (show ¬ cutoff k<3 by omega),
    if_pos ht.symm, hj, cutoff_cast]
  omega

/-- The formal count at n=2M-2, with L=M/2. -/
theorem exact_before_dyadic (k : Nat) (hk : 2≤k) :
    valueAtLength (2*cutoff k-2) =
      two (k-1)*two (k-1) + ((k : Int)-1)*two (k-1) := by
  let d := k-1
  have hd : 1≤d := by omega
  have hp := cutoff_ge_two d hd
  have he : d+1=k := by omega
  have he' : 2*cutoff d=cutoff k := by rw [←cutoff_next, he]
  have h3 : 3≤cutoff k-1 := by omega
  have hlev : level (cutoff k-1)=d := level_below_top k hk
  have ht : upper (cutoff k-1) = cutoff k := by
    unfold upper
    rw [hlev, he]
  have hj := j_zero_at_top (cutoff k-1) (by omega)
  rw [show 2*cutoff k-2=2*(cutoff k-1) by omega, valueAtEven]
  simp only [EvenCount, OddCount, I, E, if_neg (show ¬cutoff k-1<3 by omega),
    if_neg (show cutoff k-1≠upper (cutoff k-1) by omega),
    if_pos (show cutoff k-1+1 = upper (cutoff k-1) by omega), hlev, hj]
  have hR : R (cutoff k-1-2) = 2*R (cutoff d-2) := by
    rw [show cutoff k-1-2=2*(cutoff d-2)+1 by omega]
    simp only [R, digit_odd, od]
  rw [hR]
  have h := R_last_even d hd
  change 2*(2*R (cutoff d-2)) - 0 + two d + 0 = two d*two d + ((k:Int)-1)*two d
  have hcast : (d:Int)=(k:Int)-1 := by omega
  simp only [Int.sub_mul, Int.one_mul, hcast] at h ⊢
  omega

#print axioms exact_cumulative
#print axioms exact_at_dyadic
#print axioms exact_before_dyadic

end SparseMod3Abstract

