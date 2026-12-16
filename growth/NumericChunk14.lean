import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1792 : chunkOK 1792 64 = true := by decide +kernel
theorem chunk_1856 : chunkOK 1856 64 = true := by decide +kernel
theorem chunkBlock14 (k : Nat) (hlo : 1792 ≤ k) (hhi : k < 1920) : numCheck k = true := by
  by_cases h1792 : k < 1856
  · exact chunk_sound chunk_1792 (by omega) h1792
  exact chunk_sound chunk_1856 (by omega) (by omega)
end UlamGrowth
