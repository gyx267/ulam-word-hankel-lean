import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2304 : chunkOK 2304 64 = true := by decide +kernel
theorem chunk_2368 : chunkOK 2368 64 = true := by decide +kernel
theorem chunkBlock18 (k : Nat) (hlo : 2304 ≤ k) (hhi : k < 2432) : numCheck k = true := by
  by_cases h2304 : k < 2368
  · exact chunk_sound chunk_2304 (by omega) h2304
  exact chunk_sound chunk_2368 (by omega) (by omega)
end UlamGrowth
