import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2176 : chunkOK 2176 64 = true := by decide +kernel
theorem chunk_2240 : chunkOK 2240 64 = true := by decide +kernel
theorem chunkBlock17 (k : Nat) (hlo : 2176 ≤ k) (hhi : k < 2304) : numCheck k = true := by
  by_cases h2176 : k < 2240
  · exact chunk_sound chunk_2176 (by omega) h2176
  exact chunk_sound chunk_2240 (by omega) (by omega)
end UlamGrowth
