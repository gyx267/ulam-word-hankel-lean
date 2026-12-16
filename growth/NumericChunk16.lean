import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2048 : chunkOK 2048 64 = true := by decide +kernel
theorem chunk_2112 : chunkOK 2112 64 = true := by decide +kernel
theorem chunkBlock16 (k : Nat) (hlo : 2048 ≤ k) (hhi : k < 2176) : numCheck k = true := by
  by_cases h2048 : k < 2112
  · exact chunk_sound chunk_2048 (by omega) h2048
  exact chunk_sound chunk_2112 (by omega) (by omega)
end UlamGrowth
