import AltWord
namespace AltDefect
open UlamGrowth UlamStructure

theorem short_right (n l : Nat) (i:Int) (hn:5≤n) (hl:0<l ∧ l≤2)
  (hi:0≤i ∧ i<(n:Int)) :
  evalCut (word 0 n i) l = literal (n-l-1) i := by
  rw [cut_side n l i hn (by omega) hi]
  by_cases h : i<((n-l:Nat):Int)
  · simp [h,hl.2]
  · have hleft : ¬n-l≤2 := by omega
    have ho : ¬(0≤i ∧ i<(n-l-1+1:Nat)) := by omega
    simp only [if_neg h,decide_eq_false hleft,Bool.false_and,literal,if_neg ho]

theorem short_left (n j : Nat) (i:Int) (hn:5≤n) (hj:0<j ∧ j≤2)
  (hi:0≤i ∧ i<(n:Int)) :
  evalCut (word 0 n i) (n-j) = literal (n-j-1) (i-j) := by
  rw [cut_side n (n-j) i hn (by omega) hi,show n-(n-j)=j by omega]
  by_cases h : i<(j:Int)
  · have hl : ¬n-j≤2 := by omega
    have ho : ¬(0≤i-j ∧ i-j<(n-j-1+1:Nat)) := by omega
    simp only [if_pos h,decide_eq_false hl,Bool.false_and,literal,if_neg ho]
  · simp [h,hj.2]

theorem count_four (p : Nat→Bool) (m:Nat)
    (hm : ∀ j, 2≤j → j<m+2 → p j = false) :
    (List.range (m+4)).countP p =
       (p 0).toNat+(p (m+3)).toNat+(p 1).toNat+(p (m+2)).toNat := by
  have hr : List.range (m+4) =
     ((0::1::(List.range m).map (fun j=>j+2))++[m+2])++[m+3] := by
    rw [@List.range_succ (m+3),@List.range_succ (m+2),
        @List.range_succ_eq_map (m+1),@List.range_succ_eq_map m]
    simp [List.map_map,Function.comp_def]
  have hz : ((List.range m).map (fun j=>j+2)).countP p=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    have := List.mem_range.mp hj
    simp [hm (j+2) (by omega) (by omega)]
  simp only [hr,List.countP_append,List.countP_cons,List.countP_nil,hz,Nat.zero_add]
  cases p 0 <;> cases p 1 <;> cases p (m+2) <;> cases p (m+3) <;> rfl

theorem big_step (m:Nat) (i:Int) (hi:0≤i ∧ i<(m+5:Nat)) :
   literal (m+4) i = unique4 (literal (m+3) i) (literal (m+3) (i-1))
        (literal (m+2) i) (literal (m+2) (i-2)) := by
  let n:=m+5
  let p:=fun k=>evalCut (word 0 n i) (k+1)
  have hh (k:Nat) (hk:2≤k) (hc:k<m+2) : p k=false := by
    dsimp [p]
    rw [cut_side n (k+1) i (by dsimp [n];omega) (by dsimp [n];omega) hi]
    have h₁ : ¬k+1≤2 := by omega
    have h₂ : ¬n-(k+1)≤2 := by dsimp [n];omega
    simp [h₁,h₂]
  have e₀ : p 0 = literal (m+3) i := by
    dsimp [p]; exact short_right n 1 i (by dsimp [n];omega) (by decide) hi
  have e₁ : p 1 = literal (m+2) i := by
    dsimp [p]; exact short_right n 2 i (by dsimp [n];omega) (by decide) hi
  have e₂ : p (m+2) = literal (m+2) (i-2) := by
    dsimp [p]
    rw [show m+2+1=n-2 by dsimp [n];omega]
    exact short_left n 2 i (by dsimp [n];omega) (by decide) hi
  have e₃ : p (m+3) = literal (m+3) (i-1) := by
    dsimp [p]
    rw [show m+3+1=n-1 by dsimp [n]]
    exact short_left n 1 i (by dsimp [n];omega) (by decide) hi
  have hlen : (word 0 n i).length ≠ 1 := by simp [n]
  change (if 0≤i ∧ i<(m+5:Nat) then ulam (word 0 n i) else false) = _
  rw [if_pos hi,ulam_rule,if_neg hlen,len]
  change ((List.range (m+4)).countP p == 1) = _
  rw [count_four p m hh,e₀,e₁,e₂,e₃]; rfl


theorem literal_out (r:Nat) (i:Int) (h:i<0 ∨ (r:Int)<i) : literal r i=false := by
  have ho : ¬(0≤i ∧ i<(r+1:Nat)) := by omega
  simp only [literal, if_neg ho]

private theorem literal_small (r:Nat) (i:Int) (hr:r≤3) :
  literal r i= (if 0≤i ∧ i<(r+1:Nat) then fuel 4 (word 0 (r+1) i) else false) := by
  rw [literal, fuel_ok _ _ (by simp;omega)]

theorem init0 (i:Int) : literal 0 i=decide (i=0) := by
  by_cases hi : i=0
  · subst i;rw [literal_small _ _ (by decide)];decide +kernel
  · rw [literal_out 0 i (by omega),decide_eq_false hi]

theorem init1 (i:Int) : literal 1 i=false := by
  by_cases hi : 0≤i ∧ i≤1
  · rcases (show i=0 ∨ i=1 by omega) with h|h <;> subst i <;>
      rw [literal_small _ _ (by decide)] <;> decide +kernel
  · exact literal_out _ _ (by omega)

theorem literal_step (r:Nat) (i:Int) :
  literal (r+2) i = unique4 (literal (r+1) i) (literal (r+1) (i-1))
                               (literal r i) (literal r (i-2)) := by
  by_cases hi : 0≤i ∧ i<(r+3:Nat)
  · by_cases hr:2≤r
    · obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hr
      rw [show r=m+2 by omega]
      exact big_step m i (by omega)
    · rcases (show r=0 ∨ r=1 by omega) with h|h <;> subst r
      · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h|h|h <;> subst i <;>
          simp only [literal_small 0 _ (by decide),literal_small 1 _ (by decide),
            literal_small 2 _ (by decide),literal_small 3 _ (by decide)] <;> decide +kernel
      · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with h|h|h|h <;> subst i <;>
          simp only [literal_small 0 _ (by decide),literal_small 1 _ (by decide),
            literal_small 2 _ (by decide),literal_small 3 _ (by decide)] <;> decide +kernel
  · rw [literal_out (r+2) i (by omega),literal_out (r+1) i (by omega),
        literal_out (r+1) (i-1) (by omega),literal_out r i (by omega),
        literal_out r (i-2) (by omega)];rfl

/-- Flip the bit after a letters of either period-two alternating background;
    b letters follow. This is direct membership in the unequal-factor Ulam language. -/
theorem alternating_single_flip (s a b:Nat) :
    ulam (word s (a+b+1) a) =
       (if (a+b+1)%3=2 then false else noCarry a b) := by
  rw [norm_start]
  have h := noCarry_of_four_cut literal init0 init1 literal_step a b
  have hi : (0:Int)≤a ∧ (a:Int)<(a+b+1:Nat) := by omega
  simp only [literal,if_pos hi] at h
  rw [h]
  by_cases hmod:(a+b)%3=1 <;>
    simp only [hmod,if_true,if_false,show ((a+b+1)%3=2) ↔ (a+b)%3=1 by omega]

#print axioms alternating_single_flip
end AltDefect
