import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_3712 : chunkOK 3712 64 = true := by decide +kernel
theorem chunk_3776 : chunkOK 3776 64 = true := by decide +kernel
theorem chunkBlock29 (k : Nat) (hlo : 3712 ≤ k) (hhi : k < 3840) : numCheck k = true := by
  by_cases h3712 : k < 3776
  · exact chunk_sound chunk_3712 (by omega) h3712
  exact chunk_sound chunk_3776 (by omega) (by omega)
end UlamGrowth
