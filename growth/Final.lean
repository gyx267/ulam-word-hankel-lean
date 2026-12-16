import VerifiedData
import LiteralCount
import GluePacked

namespace UlamGrowth

/-- The count is over each binary word of length t+149 exactly once. -/
theorem binaryUlamGrowth1142 (t : Nat) : 1142^t ≤ 1000^t * countUlam (t+149) :=
  UlamGrowthAssembly.final_under_certificates packedFast_eq certified_edge t

theorem binaryUlamGrowth1142From149 (n : Nat) (hn : 149 ≤ n) :
    1142^(n-149) ≤ 1000^(n-149) * countUlam n := by
  have h := binaryUlamGrowth1142 (n-149)
  rwa [show n-149+149=n by omega] at h

#print axioms acceptedWords_spec
#print axioms binaryUlamGrowth1142
#print axioms binaryUlamGrowth1142From149

end UlamGrowth

