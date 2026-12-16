import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4480 : chunkOK 4480 64 = true := by decide +kernel
theorem chunk_4544 : chunkOK 4544 64 = true := by decide +kernel
theorem chunkBlock35 (k : Nat) (hlo : 4480 ≤ k) (hhi : k < 4608) : numCheck k = true := by
  by_cases h4480 : k < 4544
  · exact chunk_sound chunk_4480 (by omega) h4480
  exact chunk_sound chunk_4544 (by omega) (by omega)
end UlamGrowth
