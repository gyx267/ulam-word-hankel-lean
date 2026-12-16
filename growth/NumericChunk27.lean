import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3456 : chunkOK 3456 64 = true := by decide +kernel
theorem chunk_3520 : chunkOK 3520 64 = true := by decide +kernel
theorem chunkBlock27 (k : Nat) (hlo : 3456 ≤ k) (hhi : k < 3584) : numCheck k = true := by
  by_cases h3456 : k < 3520
  · exact chunk_sound chunk_3456 (by omega) h3456
  exact chunk_sound chunk_3520 (by omega) (by omega)
end UlamGrowth
