import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_512 : chunkOK 512 64 = true := by decide +kernel
theorem chunk_576 : chunkOK 576 64 = true := by decide +kernel
theorem chunkBlock4 (k : Nat) (hlo : 512 ≤ k) (hhi : k < 640) : numCheck k = true := by
  by_cases h512 : k < 576
  · exact chunk_sound chunk_512 (by omega) h512
  exact chunk_sound chunk_576 (by omega) (by omega)
end UlamGrowth
