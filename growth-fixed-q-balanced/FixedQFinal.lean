import FixedQCore
import BalancedSixTable
import VerifiedData

namespace UlamGrowth.FixedQ
open UlamWeightedSCC UlamGrowthAssembly

def BalancedAt (q n offset : Nat) : Prop :=
  ∃ (N : Nat) (family : Fin q → List Word),
      1142^(n-offset) ≤ 1000^(n-offset) * N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ residue q w = color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin q, N ≤ countResidue q n i.val)

theorem balanced_growth_mod5 (n : Nat) (hn : 539 ≤ n) : BalancedAt 5 n 539 :=
  balanced_of_switch BalancedSix.fast_eq packedFast_eq certified_edge 5 4 n (by decide) hn sw5

theorem balanced_growth_mod7 (n : Nat) (hn : 731 ≤ n) : BalancedAt 7 n 731 :=
  balanced_of_switch BalancedSix.fast_eq packedFast_eq certified_edge 7 6 n (by decide) hn sw7

theorem balanced_growth_mod9 (n : Nat) (hn : 347 ≤ n) : BalancedAt 9 n 347 :=
  balanced_of_switch BalancedSix.fast_eq packedFast_eq certified_edge 9 2 n (by decide) hn sw9

#print axioms balanced_growth_mod5
#print axioms balanced_growth_mod7
#print axioms balanced_growth_mod9
end UlamGrowth.FixedQ
