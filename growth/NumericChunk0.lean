import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_0 : chunkOK 0 64 = true := by decide +kernel
theorem chunk_64 : chunkOK 64 64 = true := by decide +kernel
theorem chunkBlock0 (k : Nat) (hlo : 0 ≤ k) (hhi : k < 128) : numCheck k = true := by
  by_cases h0 : k < 64
  · exact chunk_sound chunk_0 (by omega) h0
  exact chunk_sound chunk_64 (by omega) (by omega)
end UlamGrowth
