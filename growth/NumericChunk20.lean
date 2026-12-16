import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2560 : chunkOK 2560 64 = true := by decide +kernel
theorem chunk_2624 : chunkOK 2624 64 = true := by decide +kernel
theorem chunkBlock20 (k : Nat) (hlo : 2560 ≤ k) (hhi : k < 2688) : numCheck k = true := by
  by_cases h2560 : k < 2624
  · exact chunk_sound chunk_2560 (by omega) h2560
  exact chunk_sound chunk_2624 (by omega) (by omega)
end UlamGrowth
