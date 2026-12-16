import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_640 : chunkOK 640 64 = true := by decide +kernel
theorem chunk_704 : chunkOK 704 64 = true := by decide +kernel
theorem chunkBlock5 (k : Nat) (hlo : 640 ≤ k) (hhi : k < 768) : numCheck k = true := by
  by_cases h640 : k < 704
  · exact chunk_sound chunk_640 (by omega) h640
  exact chunk_sound chunk_704 (by omega) (by omega)
end UlamGrowth
