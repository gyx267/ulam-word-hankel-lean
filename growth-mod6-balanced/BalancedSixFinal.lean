import BalancedSixResult
import BalancedSixTable
import VerifiedData

namespace UlamGrowth.BalancedSix
open UlamGrowthAssembly

/-- A witnessed subset, not an assertion about the frequencies in the whole Ulam language. -/
theorem balanced_growth (n : Nat) (hn : 155 ≤ n) :
    ∃ (N : Nat) (family : Fin 6 → List Word),
      1142^(n-155) ≤ 1000^(n-155) * N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ residue w = color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin 6, N ≤ countMod6 n i.val) :=
  assemble_complete fast_eq packedFast_eq certified_edge n hn

#print axioms balanced_growth
end UlamGrowth.BalancedSix
