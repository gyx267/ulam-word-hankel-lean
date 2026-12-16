import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3584 : chunkOK 3584 64 = true := by decide +kernel
theorem chunk_3648 : chunkOK 3648 64 = true := by decide +kernel
theorem chunkBlock28 (k : Nat) (hlo : 3584 ≤ k) (hhi : k < 3712) : numCheck k = true := by
  by_cases h3584 : k < 3648
  · exact chunk_sound chunk_3584 (by omega) h3584
  exact chunk_sound chunk_3648 (by omega) (by omega)
end UlamGrowth
