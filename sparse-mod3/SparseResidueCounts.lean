import ComplementResidues

/-! Exact finite mod-3 class counts on the literal sparse layer. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure SparseMod3Abstract

/-- Number of set bits in the usual binary expansion. -/
def bitOnes (n : Nat) : Nat :=
  if n=0 then 0 else bitOnes (n/2)+n%2
termination_by n
decreasing_by omega

@[simp] theorem bitOnes_zero : bitOnes 0=0 := by rw [bitOnes]; decide

theorem bitOnes_even (q : Nat) : bitOnes (2*q)=bitOnes q := by
  by_cases hq : q=0
  · subst q
    rfl
  · conv => lhs; rw [bitOnes]
    simp only [if_neg (show 2*q≠0 by omega),show 2*q/2=q by omega,
      show 2*q%2=0 by omega,Nat.add_zero]

theorem bitOnes_odd (q : Nat) : bitOnes (2*q+1)=bitOnes q+1 := by
  conv => lhs; rw [bitOnes]
  simp only [if_neg (show 2*q+1≠0 by omega),show (2*q+1)/2=q by omega,
    show (2*q+1)%2=1 by omega]

theorem split_bitOnes (n : Nat) : disjointSplit n=2^bitOnes n := by
  by_cases hn : n=0
  · subst n
    rw [bitOnes_zero]
    decide
  · rcases parity_forms n with ⟨q,rfl|rfl⟩
    · rw [split_even,bitOnes_even,split_bitOnes q]
    · rw [split_odd,bitOnes_odd,split_bitOnes q,Nat.pow_succ']
termination_by n
decreasing_by all_goals omega

def oneFamily (n : Nat) : List Word :=
  (List.range n).map (fun a => oneWord a (n-1-a))

def twoFamily (n : Nat) : List Word :=
  if 2≤n then (tuples (n-2)).map render else []

def lowLiteral (n : Nat) : List Word := (oneFamily n ++ twoFamily n).filter ulam

/-- The words with one or two ones and their bitwise complements. -/
def literalSparse (n : Nat) : List Word := lowLiteral n ++ (lowLiteral n).map compl

@[simp] theorem oneWord_weight (a b : Nat) : (oneWord a b).count true=1 := by
  simp [oneWord,zeros,List.count_replicate]

theorem oneFamily_mem (n : Nat) (w : Word) :
    w∈oneFamily n ↔ w.length=n ∧ w.count true=1 := by
  unfold oneFamily
  constructor
  · rintro hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have ha' := List.mem_range.mp ha
    exact ⟨by rw [oneWord_len]; omega,oneWord_weight _ _⟩
  · rintro ⟨hl,hW⟩
    obtain ⟨a,b,rfl⟩ := one_ones_oneWord w hW
    rw [oneWord_len] at hl
    have hB : n-1-a=b := by omega
    exact List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),by rw [hB]⟩

theorem oneFamily_nodup (n : Nat) : (oneFamily n).Nodup := by
  unfold oneFamily List.Nodup
  rw [List.pairwise_map]
  exact List.nodup_range.imp (fun h he => h ((oneWord_eq_iff _ _ _ _).mp he).1)

theorem twoFamily_spec (n : Nat) (hn : 2≤n) :
    (twoFamily n).Nodup ∧ (∀ w, w∈twoFamily n ↔ w.length=n ∧ w.count true=2) := by
  rw [twoFamily,if_pos hn]
  simpa only [show n-2+2=n by omega] using literal_weight2_words_spec (n-2)

theorem lowLiteral_member (n : Nat) (w : Word) (hn : 2≤n) :
    w∈lowLiteral n ↔ w.length=n ∧ ulam w=true ∧ (w.count true=1 ∨ w.count true=2) := by
  rw [lowLiteral,List.mem_filter,List.mem_append,oneFamily_mem,(twoFamily_spec n hn).2]
  constructor
  · rintro ⟨⟨hL,hW⟩|⟨hL,hW⟩,hU⟩
    · exact ⟨hL,hU,.inl hW⟩
    · exact ⟨hL,hU,.inr hW⟩
  · rintro ⟨hL,hU,hW|hW⟩
    · exact ⟨.inl ⟨hL,hW⟩,hU⟩
    · exact ⟨.inr ⟨hL,hW⟩,hU⟩

theorem lowLiteral_nodup (n : Nat) (hn : 2≤n) : (lowLiteral n).Nodup := by
  have h : (oneFamily n ++ twoFamily n).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨oneFamily_nodup _,(twoFamily_spec n hn).1,?_⟩
    intro w hw v hv he
    have hW := (oneFamily_mem _ _).mp hw
    have hV := ((twoFamily_spec n hn).2 _).mp hv
    subst v
    omega
  exact h.filter _

theorem complMap_mem (l : List Word) (w : Word) :
    w ∈ l.map compl ↔ compl w∈l := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    simpa only [compl_involution] using ha
  · intro h
    exact List.mem_map.mpr ⟨compl w,h,compl_involution w⟩

theorem literalSparse_spec (n : Nat) (hn : 5≤n) :
    (literalSparse n).Nodup ∧ ∀ w, w∈literalSparse n ↔ w.length=n ∧ ulam w=true ∧
      (w.count true=1 ∨ w.count true=2 ∨ w.count true=n-2 ∨ w.count true=n-1) := by
  have hn' : 2≤n := by omega
  have hND := lowLiteral_nodup n hn'
  unfold literalSparse
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨hND,(List.pairwise_map.mpr (hND.imp (fun h he => h ((compl_eq_iff _ _).mp he)))),?_⟩
    intro w hw v hv he
    subst v
    have hw' := (lowLiteral_member n w hn').mp hw
    have hv' := (lowLiteral_member n (compl w) hn').mp ((complMap_mem _ _).mp hv)
    have hW := compl_weight w
    omega
  · intro w
    rw [List.mem_append,complMap_mem,lowLiteral_member _ _ hn',lowLiteral_member _ _ hn',
      compl_len,ulam_compl]
    have hW := compl_weight w
    constructor
    · rintro (⟨hL,hU,hL'⟩|⟨hL,hU,hR'⟩)
      · exact ⟨hL,hU,by omega⟩
      · exact ⟨hL,hU,by omega⟩
    · rintro ⟨hL,hU,hC⟩
      by_cases hC' : w.count true=1 ∨ w.count true=2
      · exact .inl ⟨hL,hU,hC'⟩
      · exact .inr ⟨hL,hU,by omega⟩

theorem oneLayer_count (n : Nat) (hn : 0<n) :
    ((oneFamily n).filter ulam).length=disjointSplit (n-1) := by
  rw [←List.countP_eq_length_filter,oneFamily,List.countP_map]
  simp only [Function.comp_def,literal_single_one_disjoint]
  unfold disjointSplit
  rw [show n-1+1=n by omega]

theorem twoLayer_count (n : Nat) (hn : 2≤n) :
    ((twoFamily n).filter ulam).length=literalCount n := by
  rw [twoFamily,if_pos hn,literalCount_concrete n hn]

theorem lowLiteral_count (n : Nat) (hn : 2≤n) :
    (lowLiteral n).length=disjointSplit (n-1)+literalCount n := by
  rw [lowLiteral,List.filter_append,List.length_append,oneLayer_count _ (by omega),
    twoLayer_count _ hn]

def classCount (l : List Word) (r : Nat) : Nat := l.countP (fun w => decide (code w=r))

theorem class_append (l l' : List Word) (r : Nat) :
    classCount (l++l') r=classCount l r+classCount l' r := by
  simp [classCount,List.countP_append]

theorem class_partition (l : List Word) :
    classCount l 0+classCount l 1+classCount l 2=l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    unfold classCount at ih ⊢
    simp only [List.countP_cons,List.length_cons]
    have h := code_bound w
    rcases (show code w=0 ∨ code w=1 ∨ code w=2 by omega) with h₀|h₁|h₂
    all_goals simp_all <;> omega

theorem class_map_compl (l : List Word) (r : Nat) (hr : r<3) :
    classCount (l.map compl) r=classCount l (inverseCode r) := by
  unfold classCount
  rw [List.countP_map]
  apply List.countP_congr
  intro w _
  simp only [Function.comp_def,decide_eq_true_eq,compl_code_iff _ _ hr]

theorem oneFamily_zero_center (n : Nat) : classCount ((oneFamily n).filter ulam) 0=0 := by
  unfold classCount
  apply List.countP_eq_zero.mpr
  intro w hw h
  obtain ⟨hM,hU⟩ := List.mem_filter.mp hw
  have hW := (oneFamily_mem n w).mp hM
  obtain ⟨a,b,rfl⟩ := one_ones_oneWord w hW.2
  exact one_never_center a b hU ((code_eq_zero _).mp (of_decide_eq_true h))

theorem twoFamily_center (n : Nat) (hn : 2≤n) :
    classCount ((twoFamily n).filter ulam) 0=centeredTwo n := by
  rw [twoFamily,if_pos hn,centeredTwo,if_pos hn]
  unfold classCount
  rw [List.countP_filter,List.countP_map]
  apply List.countP_congr
  intro t _
  simp only [Function.comp_def,Bool.and_eq_true_iff,decide_eq_true_eq,code_eq_zero]
  exact and_comm

theorem lowLiteral_center (n : Nat) (hn : 2≤n) :
    classCount (lowLiteral n) 0=centeredTwo n := by
  rw [lowLiteral,List.filter_append,class_append,oneFamily_zero_center,twoFamily_center _ hn,Nat.zero_add]

/-- The three centered classes 0,1,2 of the full literal sparse family. -/
theorem sparse_three_exact (n : Nat) (hn : 5≤n) :
    classCount (literalSparse n) 0=2*centeredTwo n ∧
    classCount (literalSparse n) 1=2^bitOnes (n-1)+literalCount n-centeredTwo n ∧
    classCount (literalSparse n) 2=2^bitOnes (n-1)+literalCount n-centeredTwo n := by
  have hL := lowLiteral_count n (by omega)
  have hC := lowLiteral_center n (by omega)
  have hP := class_partition (lowLiteral n)
  have hS := split_bitOnes (n-1)
  unfold literalSparse
  simp only [class_append,class_map_compl _ 0 (by decide),class_map_compl _ 1 (by decide),
    class_map_compl _ 2 (by decide),inverseCode]
  change classCount (lowLiteral n) 0+classCount (lowLiteral n) 0=2*centeredTwo n ∧
    classCount (lowLiteral n) 1+classCount (lowLiteral n) 2=2^bitOnes (n-1)+literalCount n-centeredTwo n ∧
    classCount (lowLiteral n) 2+classCount (lowLiteral n) 1=2^bitOnes (n-1)+literalCount n-centeredTwo n
  omega

/-- Integral form of the centered Fourier coefficient: with the two
noncentral class counts equal, this is C_0−C_1. -/
def sparseCoefficient (n : Nat) : Int :=
  (classCount (literalSparse n) 0 : Int)-(classCount (literalSparse n) 1 : Int)

theorem sparse_coefficient_exact (n : Nat) (hn : 5≤n) :
    sparseCoefficient n =
      3*(centeredTwo n:Int) - (2^bitOnes (n-1):Nat) - literalCount n := by
  obtain ⟨h₀,h₁,_⟩ := sparse_three_exact n hn
  have hP := class_partition (lowLiteral n)
  rw [lowLiteral_center n (by omega),lowLiteral_count n (by omega),split_bitOnes] at hP
  have hle : centeredTwo n≤2^bitOnes (n-1)+literalCount n := by omega
  unfold sparseCoefficient
  rw [h₀,h₁,Int.ofNat_sub hle]
  simp only [Int.ofNat_mul,Int.ofNat_add]
  omega

#print axioms literalSparse_spec
#print axioms sparse_three_exact
#print axioms sparse_coefficient_exact

end UlamTwoLiteral

