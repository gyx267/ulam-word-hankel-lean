import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2816 : chunkOK 2816 64 = true := by decide +kernel
theorem chunk_2880 : chunkOK 2880 64 = true := by decide +kernel
theorem chunkBlock22 (k : Nat) (hlo : 2816 ≤ k) (hhi : k < 2944) : numCheck k = true := by
  by_cases h2816 : k < 2880
  · exact chunk_sound chunk_2816 (by omega) h2816
  exact chunk_sound chunk_2880 (by omega) (by omega)
end UlamGrowth
