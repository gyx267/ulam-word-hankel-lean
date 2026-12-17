import OddDoubleLinearCore
import OddDoubleFinal

namespace UlamGrowth.OddDoubleLinear
open UlamGrowthAssembly
open Odd (ClosedFacts oddResidue oddCountResidue)
open OddDouble (BalancedBound oddPart)

theorem project_bound {m M L : Nat} (hle : m≤M) (hdvd : m ∣ M) :
    BalancedBound M L → BalancedBound m L := by
  classical
  rintro ⟨off,hOff,h⟩
  refine ⟨off,hOff,?_⟩
  intro n hn
  obtain ⟨N, fam, hN, hFam, hDisjoint, _⟩ := h n hn
  let lift (i : Fin m) : Fin M := ⟨i.val,Nat.lt_of_lt_of_le i.isLt hle⟩
  have hLift : ∀ {i j}, lift i = lift j → i = j := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin M => x.val) hij)
  let fam' (i : Fin m) := fam (lift i)
  have hMem : ∀ i (w : Word), w ∈ fam' i → w.length=n ∧ ulam w=true ∧ oddResidue m w=i.val := by
    intro i w hw
    obtain ⟨hLen,hU,hRes⟩ := (hFam (lift i)).2.2 w hw
    refine ⟨hLen,hU,?_⟩
    unfold oddResidue at hRes ⊢
    rw [←Nat.mod_mod_of_dvd _ hdvd,hRes]
    exact Nat.mod_eq_of_lt i.isLt
  refine ⟨N,fam',hN,?_,?_,?_⟩
  · intro i
    exact ⟨(hFam (lift i)).1,(hFam (lift i)).2.1, fun w hw => hMem i w hw⟩
  · intro i j hij w hi hj
    exact hDisjoint (lift i) (lift j) (fun e => hij (hLift e)) w hi hj
  · intro i
    rw [←(hFam (lift i)).2.1]
    unfold oddCountResidue
    apply subset_length_of_nodup (hFam (lift i)).1
    intro w hw
    obtain ⟨hl,hu,hr⟩ := hMem i w hw
    apply List.mem_filter.mpr
    exact ⟨(words_mem n w).mpr hl,by simp [hu,hr]⟩

theorem balanced_growth_double_odd_linear (q : Nat) (hqo : q%2=1) :
    BalancedBound (2*q) (155+140*(q-1)) := by
  refine ⟨offset q, by unfold offset; omega, ?_⟩
  intro n hn
  exact balanced_of_double_linear (Odd.closedFacts BalancedSix.fast_eq) packedFast_eq certified_edge
    q n (by omega) hqo hn

theorem balanced_growth_not_dvd_four_linear (m : Nat) (hm : m%4≠0) :
    BalancedBound m (155+140*(oddPart m-1)) := by
  unfold oddPart
  by_cases h : m%2=1
  · rw [if_pos h]
    exact project_bound (by omega) ⟨2,by omega⟩ (balanced_growth_double_odd_linear m h)
  · rw [if_neg h]
    have hEq : 2*(m/2)=m := by omega
    simpa only [hEq] using balanced_growth_double_odd_linear (m/2) (by omega)

#print axioms balanced_growth_double_odd_linear
#print axioms balanced_growth_not_dvd_four_linear
end UlamGrowth.OddDoubleLinear
