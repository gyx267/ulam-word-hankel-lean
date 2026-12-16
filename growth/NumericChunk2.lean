import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_256 : chunkOK 256 64 = true := by decide +kernel
theorem chunk_320 : chunkOK 320 64 = true := by decide +kernel
theorem chunkBlock2 (k : Nat) (hlo : 256 ≤ k) (hhi : k < 384) : numCheck k = true := by
  by_cases h256 : k < 320
  · exact chunk_sound chunk_256 (by omega) h256
  exact chunk_sound chunk_320 (by omega) (by omega)
end UlamGrowth
