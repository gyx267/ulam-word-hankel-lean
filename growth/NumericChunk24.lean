import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3072 : chunkOK 3072 64 = true := by decide +kernel
theorem chunk_3136 : chunkOK 3136 64 = true := by decide +kernel
theorem chunkBlock24 (k : Nat) (hlo : 3072 ≤ k) (hhi : k < 3200) : numCheck k = true := by
  by_cases h3072 : k < 3136
  · exact chunk_sound chunk_3072 (by omega) h3072
  exact chunk_sound chunk_3136 (by omega) (by omega)
end UlamGrowth
