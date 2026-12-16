import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_1664 : chunkOK 1664 64 = true := by decide +kernel
theorem chunk_1728 : chunkOK 1728 64 = true := by decide +kernel
theorem chunkBlock13 (k : Nat) (hlo : 1664 ≤ k) (hhi : k < 1792) : numCheck k = true := by
  by_cases h1664 : k < 1728
  · exact chunk_sound chunk_1664 (by omega) h1664
  exact chunk_sound chunk_1728 (by omega) (by omega)
end UlamGrowth
