import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4992 : chunkOK 4992 64 = true := by decide +kernel
theorem chunk_5056 : chunkOK 5056 64 = true := by decide +kernel
theorem chunkBlock39 (k : Nat) (hlo : 4992 ≤ k) (hhi : k < 5120) : numCheck k = true := by
  by_cases h4992 : k < 5056
  · exact chunk_sound chunk_4992 (by omega) h4992
  exact chunk_sound chunk_5056 (by omega) (by omega)
end UlamGrowth
