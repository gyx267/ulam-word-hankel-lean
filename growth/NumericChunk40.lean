import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_5120 : chunkOK 5120 64 = true := by decide +kernel
theorem chunk_5184 : chunkOK 5184 64 = true := by decide +kernel
theorem chunkBlock40 (k : Nat) (hlo : 5120 ≤ k) (hhi : k < 5248) : numCheck k = true := by
  by_cases h5120 : k < 5184
  · exact chunk_sound chunk_5120 (by omega) h5120
  exact chunk_sound chunk_5184 (by omega) (by omega)
end UlamGrowth
