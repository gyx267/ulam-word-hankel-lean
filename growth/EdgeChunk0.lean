import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_0 : checkEdgeChunk 0 8 = true := by decide +kernel
theorem edgeChunk_8 : checkEdgeChunk 8 8 = true := by decide +kernel
theorem edgeChunk_16 : checkEdgeChunk 16 8 = true := by decide +kernel
theorem edgeChunk_24 : checkEdgeChunk 24 8 = true := by decide +kernel
theorem edgeChunk_32 : checkEdgeChunk 32 8 = true := by decide +kernel
theorem edgeChunk_40 : checkEdgeChunk 40 8 = true := by decide +kernel
theorem edgeChunk_48 : checkEdgeChunk 48 8 = true := by decide +kernel
theorem edgeChunk_56 : checkEdgeChunk 56 8 = true := by decide +kernel
theorem edgeBlock0 (k : Nat) (hlo : 0 ≤ k) (hhi : k < 64) : checkEdgesAt k = true := by
  by_cases h0 : k < 8
  · exact edgeChunk_sound edgeChunk_0 (by omega) h0
  by_cases h8 : k < 16
  · exact edgeChunk_sound edgeChunk_8 (by omega) h8
  by_cases h16 : k < 24
  · exact edgeChunk_sound edgeChunk_16 (by omega) h16
  by_cases h24 : k < 32
  · exact edgeChunk_sound edgeChunk_24 (by omega) h24
  by_cases h32 : k < 40
  · exact edgeChunk_sound edgeChunk_32 (by omega) h32
  by_cases h40 : k < 48
  · exact edgeChunk_sound edgeChunk_40 (by omega) h40
  by_cases h48 : k < 56
  · exact edgeChunk_sound edgeChunk_48 (by omega) h48
  exact edgeChunk_sound edgeChunk_56 (by omega) (by omega)
end UlamGrowth
