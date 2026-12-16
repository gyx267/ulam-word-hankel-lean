import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4864 : chunkOK 4864 64 = true := by decide +kernel
theorem chunk_4928 : chunkOK 4928 64 = true := by decide +kernel
theorem chunkBlock38 (k : Nat) (hlo : 4864 ≤ k) (hhi : k < 4992) : numCheck k = true := by
  by_cases h4864 : k < 4928
  · exact chunk_sound chunk_4864 (by omega) h4864
  exact chunk_sound chunk_4928 (by omega) (by omega)
end UlamGrowth
