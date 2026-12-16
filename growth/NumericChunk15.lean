import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1920 : chunkOK 1920 64 = true := by decide +kernel
theorem chunk_1984 : chunkOK 1984 64 = true := by decide +kernel
theorem chunkBlock15 (k : Nat) (hlo : 1920 ≤ k) (hhi : k < 2048) : numCheck k = true := by
  by_cases h1920 : k < 1984
  · exact chunk_sound chunk_1920 (by omega) h1920
  exact chunk_sound chunk_1984 (by omega) (by omega)
end UlamGrowth
