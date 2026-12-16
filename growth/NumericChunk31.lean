import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3968 : chunkOK 3968 64 = true := by decide +kernel
theorem chunk_4032 : chunkOK 4032 64 = true := by decide +kernel
theorem chunkBlock31 (k : Nat) (hlo : 3968 ≤ k) (hhi : k < 4096) : numCheck k = true := by
  by_cases h3968 : k < 4032
  · exact chunk_sound chunk_3968 (by omega) h3968
  exact chunk_sound chunk_4032 (by omega) (by omega)
end UlamGrowth
