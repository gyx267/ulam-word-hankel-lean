import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1152 : chunkOK 1152 64 = true := by decide +kernel
theorem chunk_1216 : chunkOK 1216 64 = true := by decide +kernel
theorem chunkBlock9 (k : Nat) (hlo : 1152 ≤ k) (hhi : k < 1280) : numCheck k = true := by
  by_cases h1152 : k < 1216
  · exact chunk_sound chunk_1152 (by omega) h1152
  exact chunk_sound chunk_1216 (by omega) (by omega)
end UlamGrowth
