import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2944 : chunkOK 2944 64 = true := by decide +kernel
theorem chunk_3008 : chunkOK 3008 64 = true := by decide +kernel
theorem chunkBlock23 (k : Nat) (hlo : 2944 ≤ k) (hhi : k < 3072) : numCheck k = true := by
  by_cases h2944 : k < 3008
  · exact chunk_sound chunk_2944 (by omega) h2944
  exact chunk_sound chunk_3008 (by omega) (by omega)
end UlamGrowth
