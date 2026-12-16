import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1536 : chunkOK 1536 64 = true := by decide +kernel
theorem chunk_1600 : chunkOK 1600 64 = true := by decide +kernel
theorem chunkBlock12 (k : Nat) (hlo : 1536 ≤ k) (hhi : k < 1664) : numCheck k = true := by
  by_cases h1536 : k < 1600
  · exact chunk_sound chunk_1536 (by omega) h1536
  exact chunk_sound chunk_1600 (by omega) (by omega)
end UlamGrowth
