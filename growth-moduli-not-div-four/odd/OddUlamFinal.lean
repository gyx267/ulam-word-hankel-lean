import OddUlamCertificate
import BalancedSixTable
import VerifiedData
namespace UlamGrowth.Odd
open OddUlamCandidate
open UlamGrowthAssembly
theorem balanced_growth_odd (q : Nat) (hq : 1<q) (ho : q%2=1) :
    ∃ offset0 ≤ 155+(q-1)*(q*140), ∀ n ≥ offset0,
      ∃ (N : Nat) (family : Fin q → List Word),
        1142^(n-offset0) ≤ 1000^(n-offset0)*N ∧
        (∀ color, (family color).Nodup ∧ (family color).length = N ∧
          ∀ w ∈ family color, w.length=n ∧ ulam w=true ∧ oddResidue q w=color.val) ∧
        (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
        (∀ i : Fin q, N ≤ oddCountResidue q n i.val) := by
  obtain ⟨h,hh,hq',hn⟩ := pow_order (by omega : 0<q) ho
  refine ⟨offset q h, ?_, ?_⟩
  · unfold offset
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (q-1) (Nat.mul_le_mul_right 140 hq')) 155
  · intro n hn'
    exact balanced_of_odd_order (closedFacts BalancedSix.fast_eq) packedFast_eq certified_edge q h n (by omega) ho hh hn hn'

#print axioms balanced_growth_odd
end UlamGrowth.Odd
