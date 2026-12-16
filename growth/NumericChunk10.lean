import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1280 : chunkOK 1280 64 = true := by decide +kernel
theorem chunk_1344 : chunkOK 1344 64 = true := by decide +kernel
theorem chunkBlock10 (k : Nat) (hlo : 1280 ≤ k) (hhi : k < 1408) : numCheck k = true := by
  by_cases h1280 : k < 1344
  · exact chunk_sound chunk_1280 (by omega) h1280
  exact chunk_sound chunk_1344 (by omega) (by omega)
end UlamGrowth
