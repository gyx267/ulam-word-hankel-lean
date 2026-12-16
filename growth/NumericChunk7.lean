import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_896 : chunkOK 896 64 = true := by decide +kernel
theorem chunk_960 : chunkOK 960 64 = true := by decide +kernel
theorem chunkBlock7 (k : Nat) (hlo : 896 ≤ k) (hhi : k < 1024) : numCheck k = true := by
  by_cases h896 : k < 960
  · exact chunk_sound chunk_896 (by omega) h896
  exact chunk_sound chunk_960 (by omega) (by omega)
end UlamGrowth
