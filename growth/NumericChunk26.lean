import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3328 : chunkOK 3328 64 = true := by decide +kernel
theorem chunk_3392 : chunkOK 3392 64 = true := by decide +kernel
theorem chunkBlock26 (k : Nat) (hlo : 3328 ≤ k) (hhi : k < 3456) : numCheck k = true := by
  by_cases h3328 : k < 3392
  · exact chunk_sound chunk_3328 (by omega) h3328
  exact chunk_sound chunk_3392 (by omega) (by omega)
end UlamGrowth
