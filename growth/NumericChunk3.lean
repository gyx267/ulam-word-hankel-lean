import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_384 : chunkOK 384 64 = true := by decide +kernel
theorem chunk_448 : chunkOK 448 64 = true := by decide +kernel
theorem chunkBlock3 (k : Nat) (hlo : 384 ≤ k) (hhi : k < 512) : numCheck k = true := by
  by_cases h384 : k < 448
  · exact chunk_sound chunk_384 (by omega) h384
  exact chunk_sound chunk_448 (by omega) (by omega)
end UlamGrowth
