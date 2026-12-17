import OneZeroCounts

/-! The accepted literal two-one count equals the abstract recurrence at every
length. This does not count words with more than two ones. -/
namespace UlamTwoLiteral
open UlamGrowth SparseMod3Abstract

def oddOutside (t : Triple) : Bool := decide ((t.1+t.2.2)%2=1)
def oddOutsideTuples (n : Nat) : List Triple := (tuples n).filter oddOutside
def oddOutsideAccepted (n : Nat) : Nat :=
  (oddOutsideTuples n).countP (fun t => ulam (render t))

def incGap (t : Triple) : Triple := (t.1,t.2.1+1,t.2.2)

theorem oddOutside_mem (n : Nat) (t : Triple) :
    t∈oddOutsideTuples n ↔ total t=n ∧ (t.1+t.2.2)%2=1 := by
  simp [oddOutsideTuples,oddOutside,List.mem_filter,tuples_mem]

theorem oddOutside_nd (n : Nat) : (oddOutsideTuples n).Nodup :=
  (tuples_nodup n).filter _

theorem incGap_nd (n : Nat) : ((oddOutsideTuples n).map incGap).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply (oddOutside_nd n).imp
  intro a b h he
  apply h
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨x',y',z'⟩
  simp only [incGap,Prod.mk.injEq] at he ⊢
  exact ⟨he.1,by have := he.2; omega,he.2.2⟩

theorem incGap_perm (n : Nat) (hn : n%2=1) :
    ((oddOutsideTuples n).map incGap).Perm (oddOutsideTuples (n+1)) := by
  apply perm_nd_mem _ _ (incGap_nd _) (oddOutside_nd _)
  intro t
  rw [List.mem_map,oddOutside_mem]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [oddOutside_mem] at ha
    rcases a with ⟨x,y,z⟩
    change x+y+z=n ∧ (x+z)%2=1 at ha
    change x+(y+1)+z=n+1 ∧ (x+z)%2=1
    omega
  · rcases t with ⟨x,y,z⟩
    change x+y+z=n+1 ∧ (x+z)%2=1 → _
    intro ht
    have hy : 0<y := by omega
    refine ⟨(x,y-1,z),(oddOutside_mem _ _).mpr ?_,?_⟩
    · exact ⟨show x+(y-1)+z=n by omega,ht.2⟩
    · change (x,y-1+1,z)=(x,y,z)
      rw [show y-1+1=y by omega]

theorem or_count_disjoint {α : Type} (l : List α) (p q : α→Bool)
    (h : ∀ i∈l, (p i && q i)=false) :
    l.countP (fun i => p i || q i) = l.countP p + l.countP q := by
  rw [←xor_count_disjoint l p q h]
  apply List.countP_congr
  intro i hi
  have hno := h i hi
  cases hp : p i <;> cases hq : q i <;> simp_all

theorem odd_outside_count_incr (m : Nat) (hm : 3≤m) :
    oddOutsideAccepted (2*m-2) = oddOutsideAccepted (2*m-3) + extraCount m := by
  let n := 2*m-3
  have hn : n%2=1 := by dsimp [n]; omega
  have hperm := (incGap_perm n hn).countP_eq (fun t => ulam (render t))
  rw [List.countP_map] at hperm
  change (oddOutsideTuples n).countP (fun t => ulam (render (incGap t))) =
     oddOutsideAccepted (n+1) at hperm
  let old : Triple→Bool := fun t => ulam (render t)
  let added : Triple→Bool := fun t => decide (gotExtra t.1 t.2.1 t.2.2)
  have hDisj : ∀ i∈oddOutsideTuples n, (old i && added i)=false := by
    intro i hi
    rcases i with ⟨x,y,z⟩
    obtain ⟨hN,ho⟩ := (oddOutside_mem _ _).mp hi
    change x+y+z=2*m-3 at hN
    change (x+z)%2=1 at ho
    have he : y%2=0 := by omega
    by_cases hE : gotExtra x y z
    · have hOld := gotExtra_not_old x y z he ho hE
      change (ulam (twoWord x y z) && decide (gotExtra x y z))=false
      simp [hOld]
    · change (ulam (twoWord x y z) && decide (gotExtra x y z))=false
      simp [hE]
  have hcount :
      (oddOutsideTuples n).countP (fun t => ulam (render (incGap t))) =
      (oddOutsideTuples n).countP (fun t => old t || added t) := by
    apply List.countP_congr
    intro t ht
    rcases t with ⟨x,y,z⟩
    obtain ⟨hN,ho⟩ := (oddOutside_mem _ _).mp ht
    change x+y+z=2*m-3 at hN
    change (x+z)%2=1 at ho
    change ulam (twoWord x (y+1) z)=true ↔ (ulam (twoWord x y z) || decide (gotExtra x y z))=true
    rw [odd_gap_extra_step _ _ _ (by omega) ho (by omega)]
  rw [hcount,or_count_disjoint _ _ _ hDisj] at hperm
  have hExtra : (oddOutsideTuples n).countP added=extraCount m := by
    unfold oddOutsideTuples added extraCount
    rw [List.countP_filter]
    rfl
  rw [hExtra] at hperm
  change oddOutsideAccepted n + extraCount m = oddOutsideAccepted (n+1) at hperm
  change oddOutsideAccepted (2*m-2) = oddOutsideAccepted n + extraCount m
  rw [show 2*m-2=n+1 by dsimp [n]; omega,←hperm]

theorem odd_outside_odd_total (m : Nat) (hm : 3≤m) :
    oddOutsideAccepted (2*m-3) = literalCount (2*m-1) := by
  simp only [oddOutsideAccepted,oddOutsideTuples,List.countP_filter,literalCount,
    if_pos (show 2≤2*m-1 by omega),show 2*m-1-2=2*m-3 by omega]
  apply List.countP_congr
  intro t ht
  rcases t with ⟨x,y,z⟩
  have hT := (tuples_mem _ _).mp ht
  change x+y+z=2*m-3 at hT
  change (ulam (twoWord x y z) && decide ((x+z)%2=1))=true ↔ ulam (twoWord x y z)=true
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨And.left,fun hu => ⟨hu,?_⟩⟩
  by_cases ho : (x+z)%2=1
  · exact ho
  · exfalso
    have hev : (x+z)%2=0 := by omega
    obtain ⟨k,hk,hy,_⟩ := (even_outer_classification _ _ _ hev).mp hu
    have hye := specialGap_even _ ⟨k,hk,hy⟩
    omega

theorem split_even_literal (m : Nat) (hm : 3≤m) :
    literalCount (2*m)=evenOuterCount m+oddOutsideAccepted (2*m-2) := by
  simp only [literalCount,if_pos (show 2≤2*m by omega)]
  have h := bool_partition_count (tuples (2*m-2)) (fun t => ulam (render t))
        (fun t => decide ((t.1+t.2.2)%2=0))
  have ho : (tuples (2*m-2)).countP (fun t => ulam (render t) && !decide ((t.1+t.2.2)%2=0)) =
      oddOutsideAccepted (2*m-2) := by
    rw [oddOutsideAccepted,oddOutsideTuples,List.countP_filter]
    apply List.countP_congr
    intro t _
    simp only [Bool.and_eq_true_iff,oddOutside,decide_eq_true_eq]
    have hmod : (!decide ((t.1+t.2.2)%2=0))=true ↔ (t.1+t.2.2)%2=1 := by
      by_cases hh : (t.1+t.2.2)%2=0
      · simp [hh]
      · have hh' : (t.1+t.2.2)%2=1 := by omega
        simp [hh,hh']
    rw [hmod]
  rw [ho] at h
  exact h

theorem even_literal_count_exact (m : Nat) (hm : 3≤m) :
    (literalCount (2*m):Int) = EvenCount m := by
  rw [split_even_literal _ hm,odd_outside_count_incr _ hm,odd_outside_odd_total _ hm]
  simp only [Int.ofNat_add,even_outer_count_exact _ hm,odd_literal_count_exact _ hm,
    extraCount_exact _ hm,EvenCount,if_neg (show ¬m<3 by omega)]
  omega

theorem literal_two_base : literalCount 2 = 0 := by
  change ([((0,0,0) : Triple)] : List Triple).countP (fun t => ulam (render t))=0
  simp [render,adjacent_rule]

theorem literal_three_base : literalCount 3 = 2 := by
  change ([(0,0,1),(0,1,0),(1,0,0)] : List Triple).countP (fun t => ulam (render t))=2
  simp [render,adjacent_rule,zero_outer_rejected,List.countP_cons]

theorem literal_four_base : literalCount 4 = 0 := by
  have h₁ : ulam (twoWord 1 1 0)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have h₀ := (allones_membership 1 1 0 (by decide) (by decide)).mp h
    exact h₀.2 (by decide)
  have h₂ : ulam (twoWord 0 1 1)=false := by rw [ulam_two_swap,h₁]
  change ([(0,0,2),(0,1,1),(0,2,0),(1,0,1),(1,1,0),(2,0,0)] : List Triple).countP
    (fun t => ulam (render t))=0
  simp [render,adjacent_rule,h₁,h₂,zero_outer_rejected,List.countP_cons]

/-- Complete, length-wise literal linkage: no finite range restriction. -/
theorem literal_eq_value (n : Nat) : (literalCount n:Int)=valueAtLength n := by
  by_cases hn : n<5
  · have hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · rw [literal_two_base]; decide +kernel
    · rw [literal_three_base]; decide +kernel
    · rw [literal_four_base]; decide +kernel
  · rcases parity_forms n with ⟨m,rfl|rfl⟩
    · rw [valueAtEven]
      exact even_literal_count_exact _ (by omega)
    · rw [valueAtOdd,show 2*m+1=2*(m+1)-1 by omega]
      exact odd_literal_count_exact _ (by omega)

/-- The certified dyadic cumulative formula, now about literal Ulam words. -/
theorem exact_literal_cumulative (k : Nat) (hk : 1≤k) :
    prefixSum (fun j => (literalCount (j+1):Int)) (2^(k+1)) =
      4*(quadPow k).2 + ((k : Int)-4)*two k - (k:Int) + 5 := by
  simpa only [literal_eq_value] using exact_cumulative k hk

theorem exact_literal_at_dyadic (k : Nat) (hk : 2≤k) :
    2*(literalCount (2*cutoff k):Int) =
      two k*two k + ((k : Int)-1)*two k - 2 := by
  rw [literal_eq_value]
  exact exact_at_dyadic k hk

theorem exact_literal_before_dyadic (k : Nat) (hk : 2≤k) :
    (literalCount (2*cutoff k-2):Int) =
      two (k-1)*two (k-1) + ((k : Int)-1)*two (k-1) := by
  rw [literal_eq_value]
  exact exact_before_dyadic k hk

#print axioms literal_eq_value
#print axioms exact_literal_cumulative
#print axioms exact_literal_at_dyadic
#print axioms exact_literal_before_dyadic

end UlamTwoLiteral

