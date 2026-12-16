import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_128 : chunkOK 128 64 = true := by decide +kernel
theorem chunk_192 : chunkOK 192 64 = true := by decide +kernel
theorem chunkBlock1 (k : Nat) (hlo : 128 ≤ k) (hhi : k < 256) : numCheck k = true := by
  by_cases h128 : k < 192
  · exact chunk_sound chunk_128 (by omega) h128
  exact chunk_sound chunk_192 (by omega) (by omega)
end UlamGrowth
