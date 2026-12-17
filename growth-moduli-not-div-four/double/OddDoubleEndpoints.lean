import OddDoubleCore

namespace UlamGrowth.OddDouble

open OddUlamCandidate
open UlamGrowthAssembly
open Odd (ClosedFacts offset oddResidue oddCountResidue)

def BalancedBound (m bound : Nat) : Prop :=
  ∃ offset0 ≤ bound, ∀ n ≥ offset0,
    ∃ (N : Nat) (family : Fin m → List Word),
      1142^(n-offset0) ≤ 1000^(n-offset0)*N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length=n ∧ ulam w=true ∧ oddResidue m w=color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin m, N ≤ oddCountResidue m n i.val)

theorem double_of_certificates (cert : ClosedFacts) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q : Nat) (ho : q%2=1) :
    BalancedBound (2*q) (155+(q-1)*(q*140)) := by
  obtain ⟨h,hh,hq',hn⟩ := pow_order (by omega : 0<q) ho
  refine ⟨offset q h, ?_, ?_⟩
  · unfold offset
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (q-1) (Nat.mul_le_mul_right 140 hq')) 155
  · intro n hn'
    exact balanced_of_double_odd_order cert hf he q h n (by omega) ho hh hn hn'

def oddPart (m : Nat) := if m%2=1 then m else m/2

theorem not_divisible_by_four_of_certificates (cert : ClosedFacts) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (m : Nat) (hm : m%4 ≠ 0) :
    BalancedBound m (155+(oddPart m-1)*(oddPart m*140)) := by
  by_cases ho : m%2=1
  · unfold oddPart
    rw [if_pos ho]
    obtain ⟨h,hh,hq',hn⟩ := pow_order (by omega : 0<m) ho
    refine ⟨offset m h, ?_, ?_⟩
    · unfold offset
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (m-1) (Nat.mul_le_mul_right 140 hq')) 155
    · intro n hn'
      exact Odd.balanced_of_odd_order cert hf he m h n (by omega) ho hh hn hn'
  · unfold oddPart
    rw [if_neg ho]
    have hEq : 2*(m/2)=m := by omega
    simpa only [hEq] using double_of_certificates cert hf he (m/2) (by omega)

#print axioms double_of_certificates
#print axioms not_divisible_by_four_of_certificates

end UlamGrowth.OddDouble
