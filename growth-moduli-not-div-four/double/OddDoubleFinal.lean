import OddDoubleEndpoints
import OddUlamFinal

namespace UlamGrowth.OddDouble

/-- Explicit exponential subfamilies for all positive moduli not divisible by four.
This does not assert equidistribution of the full language. -/
theorem balanced_growth_not_divisible_by_four (m : Nat) (hm : m%4 ≠ 0) :
    BalancedBound m (155+(oddPart m-1)*(oddPart m*140)) :=
  not_divisible_by_four_of_certificates (Odd.closedFacts BalancedSix.fast_eq)
    packedFast_eq certified_edge m hm

theorem balanced_growth_double_odd (q : Nat) (hqo : q%2=1) :
    BalancedBound (2*q) (155+(q-1)*(q*140)) :=
  double_of_certificates (Odd.closedFacts BalancedSix.fast_eq) packedFast_eq certified_edge q hqo

#print axioms balanced_growth_not_divisible_by_four
#print axioms balanced_growth_double_odd
end UlamGrowth.OddDouble
