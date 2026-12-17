import OddGapPairs
import RawAggregate
import SparseDigitEndpoints

/-! The corrected odd-length abstract count equals literal Ulam acceptance. -/
namespace UlamTwoLiteral
open SparseMod3Abstract UlamGrowth UlamStructure

theorem perm_nd_mem [DecidableEq α] (l r : List α) (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ t, t∈l ↔ t∈r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro t
  rw [nodup_count _ _ hl,nodup_count _ _ hr]
  simp only [h]

def fixedGap (n y : Nat) : List Triple :=
  (List.range (n-y+1)).map (fun x => (x,y,n-y-x))

theorem fixedGap_member (n y : Nat) (h : y≤n) (t : Triple) :
    t∈fixedGap n y ↔ total t=n ∧ t.2.1=y := by
  rcases t with ⟨a,b,c⟩
  simp only [fixedGap,List.mem_map,List.mem_range,Prod.mk.injEq,total]
  constructor
  · rintro ⟨x,hx,rfl,rfl,rfl⟩
    exact ⟨by omega,rfl⟩
  · rintro ⟨hs,rfl⟩
    exact ⟨a,by omega,rfl,rfl,by omega⟩

theorem fixedGap_nodup (n y : Nat) : (fixedGap n y).Nodup := by
  unfold fixedGap List.Nodup
  rw [List.pairwise_map]
  exact List.nodup_range.imp (fun h he => h (congrArg (fun t : Triple => t.1) he))

theorem fixedGap_perm (n y : Nat) (hy : y≤n) :
    ((tuples n).filter (fun t => decide (t.2.1=y))).Perm (fixedGap n y) := by
  apply perm_nd_mem _ _ ((tuples_nodup n).filter _) (fixedGap_nodup _ _)
  intro t
  simp [List.mem_filter,tuples_mem,fixedGap_member _ _ hy]

theorem count_fixed_gap (n y : Nat) (hy : y≤n) :
    (tuples n).countP (fun t => decide (t.2.1=y)) = n-y+1 := by
  rw [List.countP_eq_length_filter,(fixedGap_perm n y hy).length_eq]
  simp [fixedGap]

def bitA : Low := (true,false,false)
def bitB : Low := (false,false,true)

theorem evenGap_half_block (j : Nat) :
    ((tuples (2*j+1)).filter (fun t => decide (t.2.1%2=0))).Perm
      (block (2*j+1) bitA ++ block (2*j+1) bitB) := by
  apply perm_nd_mem _ _ ((tuples_nodup _).filter _) ?_ ?_
  · unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨block_nodup _ _,block_nodup _ _,?_⟩
    intro a ha b hb he
    subst b
    have ha' := (block_mem _ _ _).mp ha
    have hb' := (block_mem _ _ _).mp hb
    have hh := ha'.2.symm.trans hb'.2
    cases hh
  · intro t
    simp only [List.mem_filter,tuples_mem,decide_eq_true_eq,List.mem_append,block_mem]
    rcases t with ⟨x,y,z⟩
    change x+y+z=2*j+1 ∧ y%2=0 ↔ (x+y+z=2*j+1 ∧ low (x,y,z)=bitA) ∨
      (x+y+z=2*j+1 ∧ low (x,y,z)=bitB)
    by_cases hn : x+y+z=2*j+1
    · by_cases hy : y%2=0
      · by_cases hx : x%2=0
        · have hz : z%2=1 := by omega
          simp [low,bitA,bitB,hn,hy,show y%2≠1 by omega,hz,show x%2≠1 by omega]
        · have hx' : x%2=1 := by omega
          have hz : z%2≠1 := by omega
          simp [low,bitA,bitB,hn,hy,show y%2≠1 by omega,hz,hx']
      · have hy' : y%2=1 := by omega
        simp [low,bitA,bitB,hn,hy,hy']
    · simp [hn]

theorem raw_even_gap_odd_total (j : Nat) :
    (tuples (2*j+1)).countP (fun t =>
       tagR (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2) && decide (t.2.1%2=0)) =
      2*event j tagR := by
  have h := (evenGap_half_block j).countP_eq
    (fun t => tagR (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2))
  rw [List.countP_filter,List.countP_append,block_event,block_event] at h
  have h₁ : good (2*j+1) 1 := by unfold good; omega
  simp only [bitA,bitB,weight,Bool.toNat_false,Bool.toNat_true,Nat.zero_add,Nat.add_zero,
    h₁, if_true, show (2*j+1-1)/2=j by omega,
    transform,Bool.false_eq_true,if_false,Bool.not_true,Bool.not_false,
    Bool.true_or,Bool.false_or] at h
  change _ = event j tagR+event j tagR at h
  omega

theorem upper_is_power (m : Nat) (hm : 3≤m) :
    m=upper m ↔ ∃ k, 2≤k ∧ m=width k := by
  constructor
  · intro h
    have he : m=width (level m+1) := h
    refine ⟨level m+1,?_ ,he⟩
    by_cases h₀ : level m=0
    · rw [h₀] at he
      change m=2 at he
      omega
    · omega
  · rintro ⟨k,hk,rfl⟩
    change cutoff k=upper (cutoff k)
    unfold upper
    rw [level_at_top _ (by omega),show k-1+1=k by omega]

theorem upper_next_is_power (m : Nat) (hm : 3≤m) :
    m+1=upper m ↔ ∃ k, 2≤k ∧ m+1=width k := by
  constructor
  · intro h
    have he : m+1=width (level m+1) := h
    refine ⟨level m+1,?_ ,he⟩
    by_cases h₀ : level m=0
    · rw [h₀] at he
      change m+1=2 at he
      omega
    · omega
  · rintro ⟨k,hk,h⟩
    have hm' : m=cutoff k-1 := by change m+1=cutoff k at h; omega
    rw [hm']
    unfold upper
    rw [level_below_top _ hk,show k-1+1=k by omega]
    have hp := cutoff_pos k
    omega

def oddRaw (t : Triple) : Bool :=
  (tagR (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2)) &&
    decide (t.2.1%2=0)

def oddBlock (m : Nat) (t : Triple) : Bool :=
  decide (m=upper m ∧ t.2.1=m-2)

theorem odd_block_iff (m x y z : Nat) (hm : 3≤m) (ht : x+y+z=2*(m-2)+1) :
    (specialGap y ∧ x+z=y+1) ↔ (m=upper m ∧ y=m-2) := by
  constructor
  · rintro ⟨⟨k,hk,hy⟩,hs⟩
    change y=width k-2 at hy
    have hM := width_ge_four k hk
    have h : m=width k := by omega
    exact ⟨(upper_is_power m hm).2 ⟨k,hk,h⟩,by omega⟩
  · rintro ⟨he,hy⟩
    obtain ⟨k,hk,hM⟩ := (upper_is_power m hm).mp he
    exact ⟨⟨k,hk,by change y=width k-2; omega⟩,by omega⟩

theorem raw_supports_block (m : Nat) (t : Triple) (hm : 3≤m) (ht : total t=2*(m-2)+1)
    (hb : oddBlock m t=true) : oddRaw t=true := by
  rcases t with ⟨x,y,z⟩
  change x+y+z=2*(m-2)+1 at ht
  have hb' : m=upper m ∧ y=m-2 := of_decide_eq_true hb
  obtain ⟨k,hk,hM⟩ := (upper_is_power m hm).mp hb'.1
  have hM4 := width_ge_four k hk
  have hM2 := width_even k (by omega)
  have hY : y=gap k := by unfold gap; have := hb'.2; omega
  have ho : (x+z)%2=1 := by have := hb'.2; omega
  have hraw : rawInner x y z=1 := by
    rw [hY,raw_odd_at_gap _ _ _ hk ho,show x+z+1=width k by have := hb'.2; omega]
    exact Nat.dvd_refl _
  change (decide (rawInner x y z=1) && decide (y%2=0)) = true
  simp [hraw,show y%2=0 by have := hb'.2; omega]

theorem odd_literal_pred (m : Nat) (t : Triple) (hm : 3≤m) (ht : total t=2*(m-2)+1) :
    ulam (render t) = (oddRaw t && !oddBlock m t) := by
  rcases t with ⟨x,y,z⟩
  change ulam (twoWord x y z) = _
  change x+y+z=2*(m-2)+1 at ht
  by_cases hy : y%2=0
  · have ho : (x+z)%2=1 := by omega
    apply Bool.eq_iff_iff.mpr
    rw [even_gap_odd_membership x y z hy ho]
    change (rawInner x y z=1 ∧ ¬(specialGap y ∧ x+z=y+1)) ↔
      (decide (rawInner x y z=1) && decide (y%2=0) && !decide (m=upper m ∧ y=m-2))=true
    simp [hy,odd_block_iff m x y z hm ht]
    intro _
    constructor
    · intro hall
      by_cases htop : m=upper m
      · exact .inr (hall htop)
      · exact .inl htop
    · rintro (h₁|h₂) htop
      · exact False.elim (h₁ htop)
      · exact h₂
  · have ho : (x+z)%2=0 := by omega
    have hf : ulam (twoWord x y z)=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨k,hk,hh,_⟩ := (even_outer_classification _ _ _ ho).mp h
      exact hy (specialGap_even y ⟨k,hk,hh⟩)
    rw [hf]
    change false = (decide (rawInner x y z=1) && decide (y%2=0) && !decide (m=upper m ∧ y=m-2))
    simp [hy]

/-- Number of accepted two-one words of length n, without duplicate words. -/
def literalCount (n : Nat) : Nat :=
  if 2≤n then (tuples (n-2)).countP (fun t => ulam (render t)) else 0

theorem literalCount_concrete (n : Nat) (hn : 2≤n) :
    literalCount n = (((tuples (n-2)).map render).filter ulam).length := by
  rw [literalCount,if_pos hn,←List.countP_eq_length_filter,List.countP_map]
  rfl

theorem odd_literal_count_exact (m : Nat) (hm : 3≤m) :
    (literalCount (2*m-1):Int) = OddCount m := by
  let n := 2*(m-2)+1
  have hp := bool_partition_count (tuples n) oddRaw (oddBlock m)
  have hSame₁ : (tuples n).countP (fun t => oddRaw t && oddBlock m t) =
      (tuples n).countP (oddBlock m) := by
    apply List.countP_congr
    intro t ht
    have ht' := (tuples_mem n t).mp ht
    constructor
    · intro h
      exact (Bool.and_eq_true_iff.mp h).2
    · intro h
      exact Bool.and_eq_true_iff.mpr ⟨raw_supports_block m t hm ht' h,h⟩
  have hSame₂ : (tuples n).countP (fun t => oddRaw t && !oddBlock m t) =
      literalCount (2*m-1) := by
    rw [literalCount,if_pos (show 2≤2*m-1 by omega),show 2*m-1-2=n by dsimp [n]; omega]
    apply List.countP_congr
    intro t ht
    rw [odd_literal_pred m t hm ((tuples_mem n t).mp ht)]
  have hBlock : (tuples n).countP (oddBlock m) = if m=upper m then m else 0 := by
    by_cases htop : m=upper m
    · have hcnt := count_fixed_gap n (m-2) (by dsimp [n]; omega)
      have he : oddBlock m = (fun t => decide (t.2.1=m-2)) := by
        funext t
        unfold oddBlock
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨htop,h⟩⟩
      rw [if_pos htop,he,hcnt]
      dsimp [n]
      omega
    · rw [if_neg htop]
      apply List.countP_eq_zero.mpr
      intro t _ h
      have hh : m=upper m ∧ t.2.1=m-2 := of_decide_eq_true h
      exact htop hh.1
  have hraw : (tuples n).countP oddRaw = 2*event (m-2) tagR :=
    raw_even_gap_odd_total (m-2)
  rw [hSame₁,hSame₂,hBlock,hraw] at hp
  have hR := R_eq_raw (m-2)
  simp only [OddCount,if_neg (show ¬m<3 by omega),I,hR]
  by_cases he : m=upper m
  · simp only [if_pos he] at hp ⊢
    omega
  · simp only [if_neg he] at hp ⊢
    omega

#print axioms literalCount_concrete
#print axioms odd_literal_count_exact

end UlamTwoLiteral

