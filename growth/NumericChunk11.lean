import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1408 : chunkOK 1408 64 = true := by decide +kernel
theorem chunk_1472 : chunkOK 1472 64 = true := by decide +kernel
theorem chunkBlock11 (k : Nat) (hlo : 1408 ≤ k) (hhi : k < 1536) : numCheck k = true := by
  by_cases h1408 : k < 1472
  · exact chunk_sound chunk_1408 (by omega) h1408
  exact chunk_sound chunk_1472 (by omega) (by omega)
end UlamGrowth
