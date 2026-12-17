import SparseResidueCounts

/-! Exact strict sign and a fully finite 4/n upper bound on the sparse
center fraction. Neither conclusion concerns the complete Ulam language. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure SparseMod3Abstract

theorem gap_one_outside_produces (m x z : Nat) (hm : 3≤m)
    (hs : x+z=2*m-3) : ulam (twoWord x 1 z)=true ∧ ¬ isCentered (twoWord x 1 z) := by
  have hOdd : (x+z)%2=1 := by omega
  have hU : ulam (twoWord x 1 z)=true := by
    apply (allones_membership 1 x z (by decide) hOdd).mpr
    change 2∣x+z+1 ∧ x+z≠1
    exact ⟨⟨m-1,by omega⟩,by omega⟩
  exact ⟨hU,fun h => by have := (two_center_iff _ _ _ hU).mp h; omega⟩

theorem literal_even_lower (m : Nat) (hm : 3≤m) :
    centeredTwo (2*m)+(2*m-2)≤literalCount (2*m) := by
  let n := 2*m-2
  simp only [centeredTwo,literalCount,if_pos (show 2≤2*m by omega)]
  have h := bool_partition_count (tuples n) (fun t => ulam (render t))
    (fun t => decide (isCentered (render t)))
  have hh := count_fixed_gap n 1 (by dsimp [n]; omega)
  have hh' :
      (tuples n).countP (fun t => decide (t.2.1=1)) ≤
      (tuples n).countP (fun t => ulam (render t) && !decide (isCentered (render t))) := by
    apply List.countP_mono_left
    intro t ht hT
    rcases t with ⟨x,y,z⟩
    have hS := (tuples_mem _ _).mp ht
    change x+y+z=2*m-2 at hS
    have hY : y=1 := of_decide_eq_true hT
    subst y
    obtain ⟨hU,hC⟩ := gap_one_outside_produces m x z hm (by omega)
    change (ulam (twoWord x 1 z) && !decide (isCentered (twoWord x 1 z)))=true
    simp [hU,hC]
  rw [hh] at hh'
  change n-1+1 ≤ _ at hh'
  have hn : n-1+1=2*m-2 := by dsimp [n]; omega
  rw [hn] at hh'
  change (tuples n).countP (fun t => ulam (render t) && decide (isCentered (render t))) + (2*m-2) ≤
    (tuples n).countP (fun t => ulam (render t))
  omega

theorem twice_even_center_le (m : Nat) (hm : 3≤m) :
    2*(centeredTwo (2*m):Int)≤2*(m:Int)-2 := by
  rw [centeredTwo_even_eq_E _ hm,E]
  by_cases htop : m=upper m
  · rw [if_pos htop]
    omega
  · rw [if_neg htop]
    by_cases hnear : m+1=upper m
    · rw [if_pos hnear]
      unfold upper at hnear
      rw [cutoff_next] at hnear
      have hcast := cutoff_cast (level m)
      omega
    · rw [if_neg hnear]
      omega

theorem centered_plus_excess_lt (n : Nat) (hn : 5≤n) :
    3*(centeredTwo n:Int) < (2^bitOnes (n-1):Nat) + (literalCount n:Int) := by
  have hp : 0<(2:Nat)^bitOnes (n-1) := Nat.pow_pos (by decide)
  rcases parity_forms n with ⟨m,rfl|rfl⟩
  · have hC := twice_even_center_le m (by omega)
    have hT := literal_even_lower m (by omega)
    omega
  · rw [centeredTwo_odd _ (by omega)]
    omega

theorem sparse_coefficient_negative (n : Nat) (hn : 5≤n) :
    sparseCoefficient n<0 := by
  rw [sparse_coefficient_exact _ hn]
  have h := centered_plus_excess_lt n hn
  omega

theorem finite_center_bound (n : Nat) (hn : 5≤n) :
    (n:Int)*(centeredTwo n:Int)≤4*(literalCount n:Int) := by
  by_cases h : ∃k, 2≤k ∧ (n=2*width k ∨ n=2*width k-2)
  · obtain ⟨k,hk,rfl|rfl⟩ := h
    · rw [centeredTwo_at_width k hk]
      have ht : 2*(literalCount (2*width k):Int)=two k*two k+((k:Int)-1)*two k-2 :=
        exact_literal_at_dyadic k hk
      have hM : (4:Int)≤two k := by rw [←cutoff_cast]; exact_mod_cast width_ge_four k hk
      have hp : 0≤((k:Int)-1)*two k := Int.mul_nonneg (by omega) (by omega)
      rw [Int.ofNat_mul,show (width k:Int)=two k from cutoff_cast k]
      rw [Int.mul_assoc,Int.mul_sub,Int.mul_one]
      omega
    · have hM := width_ge_four k hk
      rw [centeredTwo_before_width k hk]
      have ht : (literalCount (2*width k-2):Int) =
          two (k-1)*two (k-1)+((k:Int)-1)*two (k-1) := exact_literal_before_dyadic k hk
      have hp := cutoff_cast (k-1)
      have hp' := cutoff_cast k
      have hL : 0≤two (k-1) := by omega
      have hkL : 0≤((k:Int)-1)*two (k-1) := Int.mul_nonneg (by omega) hL
      have hMw : (width k:Int)=2*two (k-1) := by
        rw [width_step k (by omega),Int.ofNat_mul,show (width (k-1):Int)=two (k-1) from hp]
        rfl
      rw [Int.ofNat_sub (by omega : 2≤2*width k),Int.ofNat_mul,hMw,ht]
      change (2*(2*two (k-1))-2)*two (k-1)≤
        4*(two (k-1)*two (k-1)+((k:Int)-1)*two (k-1))
      rw [←Int.mul_assoc,Int.sub_mul,Int.mul_assoc,Int.mul_assoc,Int.mul_add]
      omega
  · have hc : centeredTwo n=0 := centeredTwo_other_lengths n (by
      intro k hk
      exact ⟨fun h' => h ⟨k,hk,.inl h'⟩,fun h' => h ⟨k,hk,.inr h'⟩⟩)
    rw [hc]
    omega

theorem sparse_finite_fraction_bound (n : Nat) (hn : 5≤n) :
    (n:Int)*(classCount (literalSparse n) 0:Int)≤4*((literalSparse n).length:Int) := by
  have h := finite_center_bound n hn
  rw [(sparse_three_exact n hn).1]
  simp only [literalSparse,List.length_append,List.length_map,lowLiteral_count n (by omega),
    Int.ofNat_add,Int.ofNat_mul]
  change (n:Int)*(2*(centeredTwo n:Int))≤
    4*((disjointSplit (n-1):Int)+literalCount n+((disjointSplit (n-1):Int)+literalCount n))
  rw [Int.mul_left_comm (n:Int) 2 (centeredTwo n:Int)]
  omega

#print axioms sparse_coefficient_negative
#print axioms sparse_finite_fraction_bound
#print axioms finite_center_bound

end UlamTwoLiteral

