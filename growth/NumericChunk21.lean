import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2688 : chunkOK 2688 64 = true := by decide +kernel
theorem chunk_2752 : chunkOK 2752 64 = true := by decide +kernel
theorem chunkBlock21 (k : Nat) (hlo : 2688 ≤ k) (hhi : k < 2816) : numCheck k = true := by
  by_cases h2688 : k < 2752
  · exact chunk_sound chunk_2688 (by omega) h2688
  exact chunk_sound chunk_2752 (by omega) (by omega)
end UlamGrowth
