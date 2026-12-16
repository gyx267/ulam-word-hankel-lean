import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_4736 : chunkOK 4736 64 = true := by decide +kernel
theorem chunk_4800 : chunkOK 4800 64 = true := by decide +kernel
theorem chunkBlock37 (k : Nat) (hlo : 4736 ≤ k) (hhi : k < 4864) : numCheck k = true := by
  by_cases h4736 : k < 4800
  · exact chunk_sound chunk_4736 (by omega) h4736
  exact chunk_sound chunk_4800 (by omega) (by omega)
end UlamGrowth
