import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_768 : chunkOK 768 64 = true := by decide +kernel
theorem chunk_832 : chunkOK 832 64 = true := by decide +kernel
theorem chunkBlock6 (k : Nat) (hlo : 768 ≤ k) (hhi : k < 896) : numCheck k = true := by
  by_cases h768 : k < 832
  · exact chunk_sound chunk_768 (by omega) h768
  exact chunk_sound chunk_832 (by omega) (by omega)
end UlamGrowth
