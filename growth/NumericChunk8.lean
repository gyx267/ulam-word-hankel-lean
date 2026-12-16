import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1024 : chunkOK 1024 64 = true := by decide +kernel
theorem chunk_1088 : chunkOK 1088 64 = true := by decide +kernel
theorem chunkBlock8 (k : Nat) (hlo : 1024 ≤ k) (hhi : k < 1152) : numCheck k = true := by
  by_cases h1024 : k < 1088
  · exact chunk_sound chunk_1024 (by omega) h1024
  exact chunk_sound chunk_1088 (by omega) (by omega)
end UlamGrowth
