import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4352 : chunkOK 4352 64 = true := by decide +kernel
theorem chunk_4416 : chunkOK 4416 64 = true := by decide +kernel
theorem chunkBlock34 (k : Nat) (hlo : 4352 ≤ k) (hhi : k < 4480) : numCheck k = true := by
  by_cases h4352 : k < 4416
  · exact chunk_sound chunk_4352 (by omega) h4352
  exact chunk_sound chunk_4416 (by omega) (by omega)
end UlamGrowth
