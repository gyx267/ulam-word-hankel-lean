import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3200 : chunkOK 3200 64 = true := by decide +kernel
theorem chunk_3264 : chunkOK 3264 64 = true := by decide +kernel
theorem chunkBlock25 (k : Nat) (hlo : 3200 ≤ k) (hhi : k < 3328) : numCheck k = true := by
  by_cases h3200 : k < 3264
  · exact chunk_sound chunk_3200 (by omega) h3200
  exact chunk_sound chunk_3264 (by omega) (by omega)
end UlamGrowth
