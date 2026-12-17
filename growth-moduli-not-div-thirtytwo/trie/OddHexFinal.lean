import OddUlamFinal
import OddHexEndpoints
import HexTailCert

namespace UlamGrowth.OddHex
open OddDouble (BalancedBound)

theorem balanced_growth_sixteen_times_odd (q : Nat) (hqo : q%2=1) :
    BalancedBound (16*q) (187+(q-1)*(q*140)) :=
  hex_of_certificates (Odd.closedFacts BalancedSix.fast_eq) tailFacts packedFast_eq certified_edge q hqo

theorem balanced_growth_not_dvd_thirtytwo (m : Nat) (hm : m%32≠0) :
    BalancedBound m (187+(oddPartUpToSixteen m-1)*(oddPartUpToSixteen m*140)) :=
  not_dvd_thirtytwo_of_certificates (Odd.closedFacts BalancedSix.fast_eq) tailFacts
    packedFast_eq certified_edge m hm

#print axioms balanced_growth_sixteen_times_odd
#print axioms balanced_growth_not_dvd_thirtytwo
end UlamGrowth.OddHex
