import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4096 : chunkOK 4096 64 = true := by decide +kernel
theorem chunk_4160 : chunkOK 4160 64 = true := by decide +kernel
theorem chunkBlock32 (k : Nat) (hlo : 4096 ≤ k) (hhi : k < 4224) : numCheck k = true := by
  by_cases h4096 : k < 4160
  · exact chunk_sound chunk_4096 (by omega) h4096
  exact chunk_sound chunk_4160 (by omega) (by omega)
end UlamGrowth
