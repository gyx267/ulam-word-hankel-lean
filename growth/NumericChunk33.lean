import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4224 : chunkOK 4224 64 = true := by decide +kernel
theorem chunk_4288 : chunkOK 4288 64 = true := by decide +kernel
theorem chunkBlock33 (k : Nat) (hlo : 4224 ≤ k) (hhi : k < 4352) : numCheck k = true := by
  by_cases h4224 : k < 4288
  · exact chunk_sound chunk_4224 (by omega) h4224
  exact chunk_sound chunk_4288 (by omega) (by omega)
end UlamGrowth
