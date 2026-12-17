import RawHalving

/-! Exact carry count at the identical split of a two-one word. -/
namespace UlamTwoLiteral
open UlamStructure

/-- Number of zero digits in the ordinary binary expansion (zero is treated
as empty for use as the halving base). -/
def zeroDigits (n : Nat) : Nat :=
  if n≤1 then 0 else zeroDigits (n/2) + if n%2=0 then 1 else 0
termination_by n
decreasing_by omega

@[simp] theorem zeroDigits_zero : zeroDigits 0 = 0 := by rw [zeroDigits]; decide
@[simp] theorem zeroDigits_one : zeroDigits 1 = 0 := by rw [zeroDigits]; decide

theorem zeroDigits_even (n : Nat) (hn : 0<n) : zeroDigits (2*n) = zeroDigits n+1 := by
  rw [zeroDigits]
  simp only [if_neg (show ¬ 2*n≤1 by omega), if_pos (show 2*n%2=0 by omega),
    show 2*n/2=n by omega]

theorem zeroDigits_odd (n : Nat) : zeroDigits (2*n+1) = zeroDigits n := by
  by_cases hn : n=0
  · subst n
    simp
  · rw [zeroDigits]
    simp only [if_neg (show ¬ 2*n+1≤1 by omega), if_neg (show (2*n+1)%2≠0 by omega),
      show (2*n+1)/2=n by omega, Nat.add_zero]

theorem parity_forms (n : Nat) : ∃ a, n=2*a ∨ n=2*a+1 :=
  ⟨n/2, by omega⟩

theorem noCarry_zero_left (n : Nat) : noCarry 0 n = true := by simp [noCarry]
theorem noCarry_zero_right (n : Nat) : noCarry n 0 = true := by simp [noCarry]
theorem noCarry_comm (a b : Nat) : noCarry a b = noCarry b a := by simp [noCarry,Nat.and_comm]

/-- At a geometric identical-half cut, if its half is an Ulam word, the
uncorrected count is 2 to the number of binary zero digits of the gap.
For positive gap the previous raw count agrees as well. -/
theorem raw_identical (x y z : Nat) (hy : x+z=y) (hd : noCarry x z = true) :
    rawInner x y z = 2^(zeroDigits y) ∧ (0<y → rawPrev x y z = 2^(zeroDigits y)) := by
  by_cases hz : y=0
  · have hx0 : x=0 := by omega
    have hz0 : z=0 := by omega
    simp [hz,hx0,hz0,rawInner,rawPred,noCarry,List.range_succ]
  · rcases parity_forms x with ⟨a,rfl|rfl⟩ <;> rcases parity_forms z with ⟨b,rfl|rfl⟩
    · have h₂ : y=2*(a+b) := by omega
      have hpos : 0<a+b := by omega
      have hnc : noCarry a b=true := by simpa only [digits00] using hd
      have hh := raw_identical a (a+b) b rfl hnc
      have hr := hh.1
      have hp := hh.2 hpos
      have he := raw_halve_even a (a+b) b false false
      have hp' := rawPrev_halve_even a (a+b) b false false
      rw [h₂, zeroDigits_even _ hpos, Nat.pow_succ]
      simp [Bool.toNat_false] at he hp'
      rw [he, hp', hr, hp]
      constructor
      · omega
      · intro _
        omega
    · have h₂ : y=2*(a+b)+1 := by omega
      have hnc : noCarry a b=true := by simpa only [digits01] using hd
      have hh := (raw_identical a (a+b) b rfl hnc).1
      have he := raw_halve_odd a (a+b) b false true
      have hp' := rawPrev_halve_odd a (a+b) b false true
      rw [h₂, zeroDigits_odd]
      simp at he hp'
      rw [he, hp', hh]
      exact ⟨rfl,fun _ => rfl⟩
    · have h₂ : y=2*(a+b)+1 := by omega
      have hnc : noCarry a b=true := by simpa only [digits10] using hd
      have hh := (raw_identical a (a+b) b rfl hnc).1
      have he := raw_halve_odd a (a+b) b true false
      have hp' := rawPrev_halve_odd a (a+b) b true false
      rw [h₂, zeroDigits_odd]
      simp at he hp'
      rw [he, hp', hh]
      exact ⟨rfl,fun _ => rfl⟩
    · simp [digits11] at hd
termination_by y
decreasing_by all_goals omega

theorem zeroDigits_of_pow_sub_one (k : Nat) : zeroDigits (2^k-1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0<2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ', show 2*2^k-1=2*(2^k-1)+1 by omega, zeroDigits_odd, ih]

theorem zeroDigits_zero_decompose (n : Nat) (h : zeroDigits n=0) :
    ∃ k : Nat, n=2^k-1 := by
  by_cases hn : n=0
  · exact ⟨0,by simp [hn]⟩
  · rcases parity_forms n with ⟨a,rfl|rfl⟩
    · rw [zeroDigits_even a (by omega)] at h
      omega
    · rw [zeroDigits_odd] at h
      obtain ⟨k,hk⟩ := zeroDigits_zero_decompose a h
      have hp : 0<2^k := Nat.pow_pos (by decide)
      refine ⟨k+1,?_⟩
      rw [Nat.pow_succ',hk]
      omega
termination_by n
decreasing_by omega

theorem even_one_zero_classification (y : Nat) (hp : 0<y) (he : y%2=0) :
    zeroDigits y=1 ↔ ∃ k, 2≤k ∧ y=2^k-2 := by
  constructor
  · intro hd
    let q := y/2
    have hq : 0<q := by dsimp [q]; omega
    have hry : y=2*q := by dsimp [q]; omega
    have hz : zeroDigits q=0 := by rw [hry,zeroDigits_even _ hq] at hd; omega
    obtain ⟨j,hj⟩ := zeroDigits_zero_decompose q hz
    have hjpos : 0<j := by
      by_cases h : j=0
      · simp [h] at hj
        omega
      · omega
    have hpow : 0<2^j := Nat.pow_pos (by decide)
    refine ⟨j+1, by omega, ?_⟩
    rw [Nat.pow_succ',hry,hj]
    omega
  · rintro ⟨k,hk,h⟩
    let j := k-1
    have hj : 0<j := by dsimp [j]; omega
    have heq : j+1=k := by dsimp [j]; omega
    have hp' : 1<2^j := Nat.one_lt_two_pow (by omega)
    rw [←heq,Nat.pow_succ'] at h
    rw [h, show 2*2^j-2=2*(2^j-1) by omega, zeroDigits_even _ (by omega),
      zeroDigits_of_pow_sub_one]

/-- A removed equal split leaves exactly one middle split at a positive,
even gap iff that gap is the special 2^k-2 with k≥2. -/
theorem identical_even_single_middle (x y z : Nat) (hy : x+z=y) (hd : noCarry x z=true)
    (hp : 0<y) (he : y%2=0) :
    inner x y z=1 ↔ ∃ k, 2≤k ∧ y=2^k-2 := by
  rw [inner_equals_raw_sub, (raw_identical x y z hy hd).1, removed, if_pos ⟨hy,hd⟩,
    ←even_one_zero_classification y hp he]
  constructor
  · intro h
    have h₂ : (2:Nat)^zeroDigits y=2 := by omega
    by_cases h₁ : zeroDigits y=1
    · exact h₁
    · rcases (show zeroDigits y<1 ∨ 1<zeroDigits y by omega) with hl|hr
      · have hlt := Nat.pow_lt_pow_of_lt (a:=2) (by decide) hl
        omega
      · have hlt := Nat.pow_lt_pow_of_lt (a:=2) (by decide) hr
        omega
  · rintro h
    rw [h]

#print axioms raw_identical
#print axioms identical_even_single_middle

end UlamTwoLiteral

