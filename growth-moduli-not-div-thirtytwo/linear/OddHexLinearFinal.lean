import OddHexFinal
import OddHexLinearEndpoints

namespace UlamGrowth.OddHexLinear
open OddDouble (BalancedBound)
open OddHex (oddPartUpToSixteen tailFacts)

theorem balanced_growth_not_dvd_thirtytwo_linear (m : Nat) (hm : m%32≠0) :
    BalancedBound m (187+140*(oddPartUpToSixteen m-1)) :=
  not_dvd_thirtytwo_linear_of_certificates (Odd.closedFacts BalancedSix.fast_eq) tailFacts
    packedFast_eq certified_edge m hm

#print axioms balanced_growth_not_dvd_thirtytwo_linear
end UlamGrowth.OddHexLinear
