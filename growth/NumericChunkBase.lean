import FastNumeric
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def chunkOK (i n : Nat) : Bool := (List.range n).all (fun j => numCheck (i+j))
theorem chunk_sound {i n k : Nat} (hc : chunkOK i n = true) (hi : i ≤ k) (hk : k < i+n) : numCheck k = true := by
  have hp := List.all_eq_true.mp hc (k-i) (List.mem_range.mpr (by omega))
  rwa [show i+(k-i)=k by omega] at hp
end UlamGrowth
