import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3840 : chunkOK 3840 64 = true := by decide +kernel
theorem chunk_3904 : chunkOK 3904 64 = true := by decide +kernel
theorem chunkBlock30 (k : Nat) (hlo : 3840 ≤ k) (hhi : k < 3968) : numCheck k = true := by
  by_cases h3840 : k < 3904
  · exact chunk_sound chunk_3840 (by omega) h3840
  exact chunk_sound chunk_3904 (by omega) (by omega)
end UlamGrowth
