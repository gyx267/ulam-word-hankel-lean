import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_5248 : chunkOK 5248 64 = true := by decide +kernel
theorem chunk_5312 : chunkOK 5312 47 = true := by decide +kernel
theorem chunkBlock41 (k : Nat) (hlo : 5248 ≤ k) (hhi : k < 5359) : numCheck k = true := by
  by_cases h5248 : k < 5312
  · exact chunk_sound chunk_5248 (by omega) h5248
  exact chunk_sound chunk_5312 (by omega) (by omega)
end UlamGrowth
