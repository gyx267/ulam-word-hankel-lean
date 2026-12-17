import SparseDigitAbstract

/-! The dyadic summation for the corrected abstract sequence.
The definitions below encode the arithmetic correction terms in Appendix II;
there is no theorem about recursive Ulam membership in this module. -/

namespace SparseMod3Abstract

theorem cutoff_ge_two (k : Nat) (hk : 1 ≤ k) : 2 ≤ cutoff k := by
  cases k with
  | zero => omega
  | succ j =>
    have hp := cutoff_pos j
    rw [cutoff_next]
    omega

theorem cutoff_cast (k : Nat) : ((cutoff k : Nat) : Int) = two k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cutoff_next, two_next, Int.ofNat_mul, ih]
    rfl

theorem sum_congr_below (f g : Nat→Int) (n : Nat) (h : ∀ j, j < n → f j = g j) :
    prefixSum f n = prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum_next, prefixSum_next, h n (by omega)]
    rw [ih (fun j hj => h j (by omega))]

theorem sum_split (f : Nat→Int) (a b : Nat) :
    prefixSum f (a+b) = prefixSum f a + prefixSum (fun j => f (a+j)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, prefixSum_next, ih, prefixSum_next]
    omega

theorem sum_indicator (c : Int) (t n : Nat) :
    prefixSum (fun i => if i=t then c else 0) n = if t<n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixSum_next, ih]
    by_cases h : t=n
    · subst t
      simp
    · by_cases hh : t<n
      · have hh' : t<n+1 := by omega
        simp [hh, hh', Ne.symm h]
      · have hh' : ¬t<n+1 := by omega
        simp [hh, hh', Ne.symm h]

theorem sum_constant (c : Int) (n : Nat) :
    prefixSum (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [prefixSum_next, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sum_swap (f : Nat→Nat→Int) (a b : Nat) :
    prefixSum (fun i => prefixSum (f i) b) a =
      prefixSum (fun j => prefixSum (fun i => f i j) a) b := by
  induction a with
  | zero => simpa using (sum_constant 0 b).symm
  | succ a ih =>
    rw [prefixSum_next, ih]
    simp only [prefixSum_next, sum_add]

/-- One less than the bit-length of the predecessor of the pair index. -/
def level (m : Nat) : Nat := (m-1).log2

/-- Upper endpoint of the dyadic band (2^k, 2^(k+1)] containing m. -/
def upper (m : Nat) : Nat := cutoff (level m+1)

/-- The identical-cut exclusion, supported at the upper endpoint. -/
def I (m : Nat) : Int := if m = upper m then (m : Int) else 0

/-- The even-gap exceptions, supported at the two top indices of a band. -/
def E (m : Nat) : Int :=
  if m = upper m then (m : Int)-1 else if m+1 = upper m then two (level m) else 0

/-- The one-interior-zero correction, expressed as a sum of indicators. -/
def J (m : Nat) : Int :=
  prefixSum (fun a => if m + cutoff (a+1) = upper m then two (level m) else 0)
    (level m-1)

/-- The abstract value at length 2m-1 (for m≥1). -/
def OddCount (m : Nat) : Int :=
  if m<3 then if m=2 then 2 else 0
  else 2*R (m-2) - I m

/-- The abstract value at length 2m. -/
def EvenCount (m : Nat) : Int :=
  if m<3 then 0 else OddCount m + E m + J m

def delta (m : Nat) : Int :=
  if m=2 then -2
  else - (if m = upper m then (m : Int)+1 else 0) +
       (if m+1 = upper m then two (level m) else 0) + J m

theorem pair_corrected (j : Nat) :
    OddCount (j+2) + EvenCount (j+2) = 4*R j + delta (j+2) := by
  cases j with
  | zero =>
    simp [OddCount, EvenCount, delta, R, digit_zero, init]
  | succ j =>
    have hm : ¬ j+1+2 < 3 := by omega
    have hm' : j+1+2 ≠ 2 := by omega
    have hd : j+1+2-2 = j+1 := by omega
    change OddCount (j+1+2) + EvenCount (j+1+2) =
      4*R (j+1) + delta (j+1+2)
    simp only [EvenCount, OddCount, delta, hm, hm', hd, if_false]
    unfold I E
    by_cases hu : j+1+2 = upper (j+1+2)
    · have hu' : j+1+2+1 ≠ upper (j+1+2) := by omega
      simp only [if_pos hu, if_neg hu']
      omega
    · simp only [if_neg hu]
      omega

theorem band_level (k i : Nat) (hi : i < cutoff k) : level (cutoff k + 1 + i) = k := by
  have hp := cutoff_pos k
  have harg : cutoff k+1+i-1 = cutoff k+i := by omega
  have hz : cutoff k+i ≠ 0 := by omega
  unfold level
  rw [harg]
  have hl : k ≤ (cutoff k+i).log2 := (Nat.le_log2 hz).2 (by
    change cutoff k ≤ cutoff k+i
    omega)
  have hr : (cutoff k+i).log2 < k+1 := (Nat.log2_lt hz).2 (by
    change cutoff k+i < cutoff (k+1)
    rw [cutoff_next]
    omega)
  omega

theorem band_delta (k : Nat) (hk : 1 ≤ k) :
    prefixSum (fun i => delta (cutoff k + 1 + i)) (cutoff k) =
      ((k : Int)-2)*two k - 1 := by
  let L := cutoff k
  let l := two k
  have hL : 2 ≤ L := cutoff_ge_two k hk
  have hcast : (L : Int) = l := cutoff_cast k
  let f : Nat → Nat → Int := fun i a =>
    if L+1+i+cutoff (a+1)=2*L then l else 0
  let g : Nat → Int := fun i => (if i=L-1 then -(2*l+1) else 0) +
    (if i=L-2 then l else 0) + prefixSum (f i) (k-1)
  have hcongr : prefixSum (fun i => delta (L+1+i)) L = prefixSum g L := by
    apply sum_congr_below
    intro i hi
    have hl : level (L+1+i) = k := band_level k i hi
    have hu : upper (L+1+i) = 2*L := by
      simp only [upper, hl, cutoff_next, L]
    have hbase : L+1+i ≠ 2 := by omega
    have he : (L+1+i=2*L) ↔ i=L-1 := by omega
    have he' : (L+1+i+1=2*L) ↔ i=L-2 := by omega
    simp only [delta, hbase, if_false, hu, J, hl, g, f, l, he, he']
    by_cases h : i=L-1
    · have hi' : L+1+i = 2*L := he.2 h
      have hi'' : ((L+1+i : Nat) : Int) = 2*two k := by
        simp only [hi', Int.ofNat_mul, hcast, l]
        rfl
      simp only [if_pos h, hi'']
    · simp only [if_neg h, Int.neg_zero]
  have hj : prefixSum (fun i => prefixSum (f i) (k-1)) L = ((k : Int)-1)*l := by
    rw [sum_swap]
    have hx : prefixSum (fun a => prefixSum (fun i => f i a) L) (k-1) =
        prefixSum (fun _ => l) (k-1) := by
      apply sum_congr_below
      intro a ha
      have hp : cutoff (a+1)>0 := cutoff_pos _
      have hlt : cutoff (a+1)<L := by
        change 2^(a+1)<2^k
        exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
      have he (i : Nat) : (L+1+i+cutoff (a+1)=2*L) ↔ i=L-cutoff (a+1)-1 := by omega
      simp only [f, he, sum_indicator]
      simp only [show L-cutoff (a+1)-1<L by omega, if_true]
    rw [hx, sum_constant, Int.ofNat_sub hk]
    rfl
  change prefixSum (fun i => delta (L+1+i)) L = _
  rw [hcongr]
  unfold g
  simp only [sum_add, sum_indicator, show L-1<L by omega, show L-2<L by omega, if_true, hj]
  change -(2*l+1)+l+((k : Int)-1)*l = ((k : Int)-2)*l - 1
  simp only [Int.sub_mul, Int.one_mul]
  omega

def deltaPrefix (k : Nat) : Int :=
  prefixSum (fun i => delta (i+2)) (cutoff k-1)

theorem deltaPrefix_next (k : Nat) (hk : 1 ≤ k) :
    deltaPrefix (k+1) = deltaPrefix k + ((k : Int)-2)*two k - 1 := by
  have hL := cutoff_pos k
  unfold deltaPrefix
  rw [cutoff_next, show 2*cutoff k-1=(cutoff k-1)+cutoff k by omega, sum_split]
  have hh : prefixSum (fun i => delta (cutoff k-1+i+2)) (cutoff k) =
      prefixSum (fun i => delta (cutoff k+1+i)) (cutoff k) := by
    apply sum_congr_below
    intro i _
    congr 1
    omega
  -- Reduce the applied function in the new sum before rewriting.
  change prefixSum (fun i => delta (i+2)) (cutoff k-1) +
      prefixSum (fun i => delta (cutoff k-1+i+2)) (cutoff k) = _
  rw [hh, band_delta k hk]
  omega

theorem deltaPrefix_closed (k : Nat) (hk : 1 ≤ k) :
    deltaPrefix k = ((k : Int)-4)*two k - (k : Int) + 5 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      decide
    · have hk' : 1≤k := by omega
      change deltaPrefix (k+1) = (((k+1 : Nat) : Int)-4)*two (k+1) -
        ((k+1 : Nat) : Int) + 5
      rw [deltaPrefix_next k hk', ih hk', two_next]
      simp only [Int.natCast_succ]
      rw [show (k : Int)+1-4 = (k : Int)-3 by omega]
      rw [Int.mul_left_comm ((k : Int)-3) 2 (two k)]
      simp only [Int.sub_mul]
      omega

/-- Sum of the abstract values of lengths 1 through 2^(k+1), when k≥1.
Lengths 1 and 2 (pair m=1) have value zero. -/
def cumulative (k : Nat) : Int :=
  prefixSum (fun j => OddCount (j+2) + EvenCount (j+2)) (cutoff k-1)

theorem cumulative_closed (k : Nat) (hk : 1≤k) :
    cumulative k = 4*(quadPow k).2 + ((k : Int)-4)*two k - (k : Int) + 5 := by
  have hh : prefixSum R (cutoff k-1) = P k - two k := by
    have hs : cutoff k-1+1=cutoff k := by have := cutoff_pos k; omega
    have h := prefixSum_next R (cutoff k-1)
    rw [hs, dyadic_last] at h
    unfold P
    omega
  unfold cumulative
  simp only [pair_corrected, sum_add, sum_mul, hh]
  change 4*(P k - two k) + deltaPrefix k = _
  rw [P_closed_quadratic, deltaPrefix_closed k hk]
  omega

#print axioms band_delta
#print axioms cumulative_closed

end SparseMod3Abstract

