import PadWitnessPacked
import UlamWeightedSCCFast
namespace UlamGrowth
open UlamWeightedSCC
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkEdgesAt (i : Nat) : Bool := (row i).edges.all (fun e =>
  decide (stepWith fast 13 (decode (row i).bits) e.1 = some (decode (row e.2).bits)))
def checkEdgeChunk (i n : Nat) : Bool := (List.range n).all (fun j => checkEdgesAt (i+j))
theorem edgeChunk_sound {i n k : Nat} (hc : checkEdgeChunk i n = true) (hi : i ≤ k) (hk : k < i+n) : checkEdgesAt k = true := by
  have hp := List.all_eq_true.mp hc (k-i) (List.mem_range.mpr (by omega))
  rwa [show i+(k-i)=k by omega] at hp
end UlamGrowth
