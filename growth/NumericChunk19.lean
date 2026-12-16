import NumericChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk_2432 : chunkOK 2432 64 = true := by decide +kernel
theorem chunk_2496 : chunkOK 2496 64 = true := by decide +kernel
theorem chunkBlock19 (k : Nat) (hlo : 2432 ≤ k) (hhi : k < 2560) : numCheck k = true := by
  by_cases h2432 : k < 2496
  · exact chunk_sound chunk_2432 (by omega) h2432
  exact chunk_sound chunk_2496 (by omega) (by omega)
end UlamGrowth
