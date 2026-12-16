import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4608 : chunkOK 4608 64 = true := by decide +kernel
theorem chunk_4672 : chunkOK 4672 64 = true := by decide +kernel
theorem chunkBlock36 (k : Nat) (hlo : 4608 ≤ k) (hhi : k < 4736) : numCheck k = true := by
  by_cases h4608 : k < 4672
  · exact chunk_sound chunk_4608 (by omega) h4608
  exact chunk_sound chunk_4672 (by omega) (by omega)
end UlamGrowth
