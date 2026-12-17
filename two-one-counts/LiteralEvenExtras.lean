import LiteralOddCount

/-! The even-outside component is exactly the two exceptional arithmetic terms E. -/
namespace UlamTwoLiteral
open UlamGrowth SparseMod3Abstract

def evenOuterCount (m : Nat) : Nat :=
  (tuples (2*m-2)).countP (fun t => ulam (render t) && decide ((t.1+t.2.2)%2=0))

theorem even_outer_fixed_cases (m x y z : Nat) (hm : 3≤m) (ht : x+y+z=2*m-2) :
    (ulam (twoWord x y z)=true ∧ (x+z)%2=0) ↔
      ((m+1=upper m ∧ y=m-1 ∧ x%2=0 ∧ z%2=0) ∨
       (m=upper m ∧ y=m-2 ∧ 0<x ∧ 0<z)) := by
  constructor
  · rintro ⟨hu,he⟩
    obtain ⟨k,hk,hy,hh⟩ := (even_outer_classification x y z he).mp hu
    have hM := width_ge_four k hk
    change y=width k-2 at hy
    rcases hh with ⟨hs,hx,hz⟩|⟨hs,hx,hz⟩
    · change x+z=width k-2 at hs
      have he : m+1=width k := by omega
      exact .inl ⟨(upper_next_is_power m hm).2 ⟨k,hk,he⟩,by omega,hx,hz⟩
    · have he : m=width k := by omega
      exact .inr ⟨(upper_is_power m hm).2 ⟨k,hk,he⟩,by omega,hx,hz⟩
  · rintro (⟨he,hy,hx,hz⟩|⟨he,hy,hx,hz⟩)
    · obtain ⟨k,hk,hM⟩ := (upper_next_is_power m hm).mp he
      have hG : y=gap k := by unfold gap; omega
      have hS : x+z=gap k := by unfold gap; omega
      have hE : (x+z)%2=0 := by omega
      exact ⟨(even_outer_classification _ _ _ hE).mpr ⟨k,hk,hG,.inl ⟨hS,hx,hz⟩⟩,hE⟩
    · obtain ⟨k,hk,hM⟩ := (upper_is_power m hm).mp he
      have hG : y=gap k := by unfold gap; omega
      have hS : x+z=width k := by omega
      have hE : (x+z)%2=0 := by rw [hS]; exact width_even _ (by omega)
      exact ⟨(even_outer_classification _ _ _ hE).mpr ⟨k,hk,hG,.inr ⟨hS,hx,hz⟩⟩,hE⟩

theorem count_fixed_gap_pred (n y : Nat) (hy : y≤n) (p : Triple→Bool) :
    (tuples n).countP (fun t => p t && decide (t.2.1=y)) =
      (List.range (n-y+1)).countP (fun x => p (x,y,n-y-x)) := by
  have h := (fixedGap_perm n y hy).countP_eq p
  rw [List.countP_filter,fixedGap,List.countP_map] at h
  exact h

theorem range_count_even (s : Nat) :
    (List.range (2*s+1)).countP (fun i => decide (i%2=0)) = s+1 := by
  rw [count_parities_extra_even]
  have h₁ : (List.range (s+1)).countP (fun i => decide (2*i%2=0)) = s+1 := by
    have h : (List.range (s+1)).countP (fun i => decide (2*i%2=0)) = (List.range (s+1)).length := by
      apply List.countP_eq_length.mpr
      intro i _
      exact decide_eq_true_eq.mpr (by omega)
    simpa only [List.length_range] using h
  have h₂ : (List.range s).countP (fun i => decide ((2*i+1)%2=0)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i _ h
    have hp := of_decide_eq_true h
    omega
  rw [h₁,h₂,Nat.add_zero]

theorem range_count_interior (s : Nat) (hs : 0<s) :
    (List.range (s+1)).countP (fun i => decide (0<i ∧ i<s)) = s-1 := by
  rw [List.range_succ,List.countP_append,List.countP_singleton,if_neg (by
    intro h; have hp := of_decide_eq_true h; omega),Nat.add_zero]
  have hR : List.range s=0::(List.range (s-1)).map Nat.succ := by
    simpa only [show s-1+1=s by omega] using (List.range_succ_eq_map (n:=s-1))
  rw [hR,List.countP_cons,List.countP_map,if_neg (by intro h; have hp := of_decide_eq_true h; omega),Nat.add_zero]
  have hl : (List.range (s-1)).countP (fun i => decide (0<i+1 ∧ i+1<s)) =
      (List.range (s-1)).length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have hp := List.mem_range.mp hi
    exact decide_eq_true_eq.mpr ⟨by omega,by omega⟩
  -- The count naturally uses the range's length, with no rounding.
  change (List.range (s-1)).countP (fun i => decide (0<i+1 ∧ i+1<s)) = s-1
  simpa only [List.length_range] using hl

theorem even_outer_count_exact (m : Nat) (hm : 3≤m) :
    (evenOuterCount m:Int) = E m := by
  by_cases htop : m=upper m
  · have hnear : m+1≠upper m := by omega
    have hh : evenOuterCount m =
        (tuples (2*m-2)).countP (fun t => decide (0<t.1 ∧ 0<t.2.2) && decide (t.2.1=m-2)) := by
      unfold evenOuterCount
      apply List.countP_congr
      intro t ht
      rcases t with ⟨x,y,z⟩
      have ht' := (tuples_mem _ _).mp ht
      change x+y+z=2*m-2 at ht'
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,render,even_outer_fixed_cases _ _ _ _ hm ht']
      exact ⟨(fun h => by
        rcases h with h|h
        · exact False.elim (hnear h.1)
        · exact ⟨h.2.2,h.2.1⟩), (fun h => .inr ⟨htop,h.2,h.1⟩)⟩
    rw [hh,count_fixed_gap_pred _ _ (by omega),
      show 2*m-2-(m-2)+1=m+1 by omega]
    have hcnt : (List.range (m+1)).countP (fun i => decide (0<i ∧ 0<2*m-2-(m-2)-i)) =
        (List.range (m+1)).countP (fun i => decide (0<i ∧ i<m)) := by
      apply List.countP_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      simp only [decide_eq_true_eq]
      omega
    rw [hcnt,range_count_interior _ (by omega),E,if_pos htop,Int.ofNat_sub (by omega)]
    rfl
  · by_cases hnear : m+1=upper m
    · let L := cutoff (level m)
      have hM : m+1=2*L := by rw [hnear]; simp only [upper,cutoff_next,L]
      have hLp : 0<L := cutoff_pos _
      have hme : (m-1)%2=0 := by omega
      have hh : evenOuterCount m =
          (tuples (2*m-2)).countP (fun t => decide (t.1%2=0) && decide (t.2.1=m-1)) := by
        unfold evenOuterCount
        apply List.countP_congr
        intro t ht
        rcases t with ⟨x,y,z⟩
        have ht' := (tuples_mem _ _).mp ht
        change x+y+z=2*m-2 at ht'
        simp only [Bool.and_eq_true_iff,decide_eq_true_eq,render,even_outer_fixed_cases _ _ _ _ hm ht']
        constructor
        · rintro (h|h)
          · exact ⟨h.2.2.1,h.2.1⟩
          · exact False.elim (htop h.1)
        · rintro ⟨hx,hy⟩
          exact .inl ⟨hnear,hy,hx,by omega⟩
      rw [hh,count_fixed_gap_pred _ _ (by omega),
        show 2*m-2-(m-1)+1=2*(L-1)+1 by omega]
      change ((List.range (2*(L-1)+1)).countP (fun i => decide (i%2=0)):Int)=E m
      rw [range_count_even,show L-1+1=L by omega,E,if_neg htop,if_pos hnear]
      exact cutoff_cast _
    · have hh : evenOuterCount m=0 := by
        unfold evenOuterCount
        apply List.countP_eq_zero.mpr
        intro t ht h
        rcases t with ⟨x,y,z⟩
        have ht' := (tuples_mem _ _).mp ht
        change x+y+z=2*m-2 at ht'
        simp only [Bool.and_eq_true_iff,decide_eq_true_eq,render,even_outer_fixed_cases _ _ _ _ hm ht'] at h
        rcases h with h|h
        · exact hnear h.1
        · exact htop h.1
      rw [hh,E,if_neg htop,if_neg hnear]
      rfl

#print axioms even_outer_count_exact

end UlamTwoLiteral

