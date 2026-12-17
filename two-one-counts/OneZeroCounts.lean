import LiteralEvenExtras

/-! Exact count of the one-internal-zero excess J. -/
namespace UlamTwoLiteral
open UlamStructure SparseMod3Abstract

def disjointSplit (n : Nat) : Nat :=
  (List.range (n+1)).countP (fun i => noCarry i (n-i))

theorem split_even (n : Nat) : disjointSplit (2*n) = disjointSplit n := by
  unfold disjointSplit
  rw [count_parities_extra_even]
  have he :
      (List.range (n+1)).countP (fun i => noCarry (2*i) (2*n-2*i)) =
        (List.range (n+1)).countP (fun i => noCarry i (n-i)) := by
    apply List.countP_congr
    intro i hi
    have := List.mem_range.mp hi
    rw [show 2*n-2*i=2*(n-i) by omega,digits00]
  have ho :
      (List.range n).countP (fun i => noCarry (2*i+1) (2*n-(2*i+1))) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    have := List.mem_range.mp hi
    rw [show 2*n-(2*i+1)=2*(n-1-i)+1 by omega,digits11]
    decide
  rw [he,ho,Nat.add_zero]

theorem split_odd (n : Nat) : disjointSplit (2*n+1) = 2*disjointSplit n := by
  unfold disjointSplit
  rw [show 2*n+1+1=2*(n+1) by omega,count_parities]
  have he :
      (List.range (n+1)).countP (fun i => noCarry (2*i) (2*n+1-2*i)) =
        (List.range (n+1)).countP (fun i => noCarry i (n-i)) := by
    apply List.countP_congr
    intro i hi
    have := List.mem_range.mp hi
    rw [show 2*n+1-2*i=2*(n-i)+1 by omega,digits01]
  have ho :
      (List.range (n+1)).countP (fun i => noCarry (2*i+1) (2*n+1-(2*i+1))) =
        (List.range (n+1)).countP (fun i => noCarry i (n-i)) := by
    apply List.countP_congr
    intro i hi
    have := List.mem_range.mp hi
    rw [show 2*n+1-(2*i+1)=2*(n-i) by omega,digits10]
  rw [he,ho,Nat.two_mul]

theorem log2_doubling (n : Nat) (b : Bool) (hn : 0<n) :
    (2*n+b.toNat).log2=n.log2+1 := by
  have hb : b.toNat≤1 := by cases b <;> decide
  have h' : 2*n+b.toNat≠0 := by omega
  have hL := Nat.log2_self_le (show n≠0 by omega)
  have hH := (Nat.log2_lt (show n≠0 by omega)).mp (show n.log2<n.log2+1 by omega)
  have h₁ : n.log2+1≤(2*n+b.toNat).log2 :=
    (Nat.le_log2 h').2 (by rw [Nat.pow_succ']; omega)
  have h₂ : (2*n+b.toNat).log2<n.log2+1+1 :=
    (Nat.log2_lt h').2 (by rw [Nat.pow_succ']; omega)
  omega

theorem log2_doubling_even (n : Nat) (hn : 0<n) : (2*n).log2=n.log2+1 :=
  log2_doubling n false hn

theorem log2_doubling_odd (n : Nat) (hn : 0<n) : (2*n+1).log2=n.log2+1 :=
  log2_doubling n true hn

theorem log2_one_zero : (1:Nat).log2=0 := by
  have h : (1:Nat).log2<1 := (Nat.log2_lt (by decide : (1:Nat)≠0)).2 (by decide)
  omega

theorem disjoint_split_power (n : Nat) (hn : 0<n) :
    disjointSplit n*2^zeroDigits n=2^(n.log2+1) := by
  rcases parity_forms n with ⟨q,rfl|rfl⟩
  · have hq : 0<q := by omega
    have h := disjoint_split_power q hq
    rw [split_even,zeroDigits_even _ hq,log2_doubling_even _ hq,Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,h]
  · by_cases hq : q=0
    · subst q
      change disjointSplit 1 * 2^zeroDigits 1 = 2^((1:Nat).log2+1)
      rw [zeroDigits_one,log2_one_zero]
      decide
    · have hp : 0<q := by omega
      have h := disjoint_split_power q hp
      rw [split_odd,zeroDigits_odd,log2_doubling_odd _ hp,Nat.pow_succ',Nat.mul_assoc,h]
termination_by n
decreasing_by all_goals omega

theorem log2_ones (k : Nat) (hk : 0<k) : (2^k-1).log2=k-1 := by
  have h₀ : 0<2^(k-1) := Nat.pow_pos (by decide)
  have h₁ : 2^k=2*2^(k-1) := width_step k hk
  have h₂ : 2^k-1≠0 := by omega
  have ha := (Nat.le_log2 h₂).2 (show 2^(k-1)≤2^k-1 by omega)
  have hb := (Nat.log2_lt h₂).2 (show 2^k-1<2^k by omega)
  omega

theorem one_zero_offset (n : Nat) (hn : 0<n) :
    zeroDigits n=1 ↔ ∃ e, e<n.log2 ∧ n+2^e+1=2^(n.log2+1) := by
  constructor
  · intro h
    rcases parity_forms n with ⟨q,rfl|rfl⟩
    · have hq : 0<q := by omega
      rw [zeroDigits_even _ hq] at h
      obtain ⟨k,hk⟩ := zeroDigits_zero_decompose q (by omega)
      have hk' : 0<k := by
        by_cases he : k=0
        · simp [he] at hk
          omega
        · omega
      have hl : q.log2=k-1 := by rw [hk,log2_ones _ hk']
      rw [log2_doubling_even _ hq,hl,show k-1+1=k by omega]
      refine ⟨0,hk',?_⟩
      have hp : 0<2^k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ',hk]
      simp only [Nat.pow_zero]
      omega
    · have hq : 0<q := by
        by_cases hq : q=0
        · simp [hq] at h
        · omega
      rw [zeroDigits_odd] at h
      obtain ⟨e,he,hbound⟩ := (one_zero_offset q hq).mp h
      rw [log2_doubling_odd _ hq]
      refine ⟨e+1,by omega,?_⟩
      rw [Nat.pow_succ' (n:=e),Nat.pow_succ' (n:=q.log2+1)]
      omega
  · rintro ⟨e,he,hh⟩
    by_cases h₀ : e=0
    · subst e
      have hPos : 2≤n.log2+1 := by omega
      have hE : (2^(n.log2+1))%2=0 := width_even _ (by omega)
      have hn0 : n%2=0 := by simp only [Nat.pow_zero] at hh; omega
      exact (even_one_zero_classification n hn hn0).mpr
        ⟨n.log2+1,hPos,by simp only [Nat.pow_zero] at hh; omega⟩
    · have hE : (2^e)%2=0 := width_even _ (by omega)
      have hE' : (2^(n.log2+1))%2=0 := width_even _ (by omega)
      have hEven : n%2=1 := by omega
      let q := n/2
      have hn' : n=2*q+1 := by dsimp [q]; omega
      have hq : 0<q := by
        by_cases hq : q=0
        · have hN : n=1 := by omega
          have hlog : n.log2=0 := by rw [hN]; exact log2_one_zero
          omega
        · omega
      have hLog : n.log2=q.log2+1 := by rw [hn']; exact log2_doubling_odd _ hq
      have hpow : 2^e=2*2^(e-1) := width_step _ (by omega)
      rw [hLog,hpow, Nat.pow_succ' (n:=q.log2+1)] at hh
      have hgap : zeroDigits q=1 := (one_zero_offset q hq).mpr ⟨e-1,by omega,by omega⟩
      rw [hn',zeroDigits_odd,hgap]
termination_by n
decreasing_by all_goals omega

def hasOneZero (m : Nat) : Prop := (m-1)%2=1 ∧ zeroDigits (m-1)=1
instance (m : Nat) : Decidable (hasOneZero m) := inferInstanceAs (Decidable (_∧_))

theorem extra_offset (m : Nat) (hm : 3≤m) :
    hasOneZero m ↔ ∃ a, a<level m-1 ∧ m+cutoff (a+1)=upper m := by
  unfold hasOneZero level upper
  constructor
  · rintro ⟨ho,hz⟩
    obtain ⟨e,he,h⟩ := (one_zero_offset (m-1) (by omega)).mp hz
    have hep : 0<e := by
      by_cases he₀ : e=0
      · rw [he₀,Nat.pow_zero] at h
        have hp : (2^((m-1).log2+1))%2=0 := width_even _ (by omega)
        omega
      · omega
    refine ⟨e-1,by omega,?_⟩
    change m+2^(e-1+1)=2^((m-1).log2+1)
    rw [show e-1+1=e by omega]
    omega
  · rintro ⟨a,ha,he⟩
    change m+2^(a+1)=2^((m-1).log2+1) at he
    have hE : (2^(a+1))%2=0 := width_even _ (by omega)
    have hE' : (2^((m-1).log2+1))%2=0 := width_even _ (by omega)
    exact ⟨by omega,(one_zero_offset (m-1) (by omega)).mpr ⟨a+1,by omega,by omega⟩⟩

theorem J_by_zero (m : Nat) (hm : 3≤m) :
    J m = if hasOneZero m then two (level m) else 0 := by
  unfold J
  by_cases hz : hasOneZero m
  · rw [if_pos hz]
    obtain ⟨a,ha,he⟩ := (extra_offset m hm).mp hz
    have hcnt := sum_indicator (two (level m)) a (level m-1)
    rw [if_pos ha] at hcnt
    conv => rhs; rw [←hcnt]
    apply sum_congr_below
    intro i hi
    have hEq : (m+cutoff (i+1)=upper m) ↔ i=a := by
      constructor
      · intro h
        have hpow : cutoff (i+1)=cutoff (a+1) := by omega
        have hLog := congrArg Nat.log2 hpow
        simp only [cutoff,Nat.log2_two_pow] at hLog
        omega
      · rintro rfl
        exact he
    simp only [hEq]
  · rw [if_neg hz]
    have hNo (a : Nat) (ha : a<level m-1) : m+cutoff (a+1)≠upper m :=
      fun h => hz ((extra_offset m hm).mpr ⟨a,ha,h⟩)
    calc
      _ = prefixSum (fun _ => (0:Int)) (level m-1) := by
        apply sum_congr_below
        intro a ha
        rw [if_neg (hNo a ha)]
      _ = 0 := by simp [sum_constant]

def extraCount (m : Nat) : Nat :=
  (tuples (2*m-3)).countP (fun t =>
    decide (gotExtra t.1 t.2.1 t.2.2) && decide ((t.1+t.2.2)%2=1))

theorem extra_shape (m x y z : Nat) (hm : 3≤m) (ht : x+y+z=2*m-3) :
    (gotExtra x y z ∧ (x+z)%2=1) ↔ (hasOneZero m ∧ y=m-2 ∧ noCarry x z=true) := by
  unfold gotExtra hasOneZero
  constructor
  · rintro ⟨⟨he,hc,hz⟩,ho⟩
    have hY : y=m-2 := by omega
    refine ⟨⟨by omega,?_⟩,hY,hc⟩
    rwa [show m-1=y+1 by omega]
  · rintro ⟨⟨ho,hz⟩,hy,hc⟩
    have hS : x+z=y+1 := by omega
    refine ⟨⟨hS,hc,?_⟩,by omega⟩
    rwa [show y+1=m-1 by omega]

theorem extraCount_exact (m : Nat) (hm : 3≤m) : (extraCount m:Int) = J m := by
  rw [J_by_zero _ hm]
  by_cases h : hasOneZero m
  · rw [if_pos h]
    have hcnt : extraCount m = disjointSplit (m-1) := by
      have ht : extraCount m = (tuples (2*m-3)).countP (fun t => noCarry t.1 t.2.2 && decide (t.2.1=m-2)) := by
        unfold extraCount
        apply List.countP_congr
        intro t ht
        rcases t with ⟨x,y,z⟩
        have ht' := (tuples_mem _ _).mp ht
        change x+y+z=2*m-3 at ht'
        simp only [Bool.and_eq_true_iff,decide_eq_true_eq,extra_shape _ _ _ _ hm ht',h,true_and]
        exact and_comm
      rw [ht,count_fixed_gap_pred _ _ (by omega),disjointSplit,show 2*m-3-(m-2)=m-1 by omega]
    have hp := disjoint_split_power (m-1) (by omega)
    rw [h.2,Nat.pow_succ] at hp
    have hEq : disjointSplit (m-1)=cutoff (level m) := by
      change disjointSplit (m-1)=2^(m-1).log2
      omega
    rw [hcnt,hEq,cutoff_cast]
  · rw [if_neg h]
    have ht : extraCount m=0 := by
      unfold extraCount
      apply List.countP_eq_zero.mpr
      intro t ht hq
      rcases t with ⟨x,y,z⟩
      have ht' := (tuples_mem _ _).mp ht
      change x+y+z=2*m-3 at ht'
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,extra_shape _ _ _ _ hm ht'] at hq
      exact h hq.1
    rw [ht]
    rfl

#print axioms disjoint_split_power
#print axioms one_zero_offset
#print axioms extraCount_exact

end UlamTwoLiteral

