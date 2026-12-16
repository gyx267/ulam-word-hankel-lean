import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_64 : checkEdgeChunk 64 8 = true := by decide +kernel
theorem edgeChunk_72 : checkEdgeChunk 72 8 = true := by decide +kernel
theorem edgeChunk_80 : checkEdgeChunk 80 8 = true := by decide +kernel
theorem edgeChunk_88 : checkEdgeChunk 88 8 = true := by decide +kernel
theorem edgeChunk_96 : checkEdgeChunk 96 8 = true := by decide +kernel
theorem edgeChunk_104 : checkEdgeChunk 104 8 = true := by decide +kernel
theorem edgeChunk_112 : checkEdgeChunk 112 8 = true := by decide +kernel
theorem edgeChunk_120 : checkEdgeChunk 120 8 = true := by decide +kernel
theorem edgeBlock1 (k : Nat) (hlo : 64 ≤ k) (hhi : k < 128) : checkEdgesAt k = true := by
  by_cases h64 : k < 72
  · exact edgeChunk_sound edgeChunk_64 (by omega) h64
  by_cases h72 : k < 80
  · exact edgeChunk_sound edgeChunk_72 (by omega) h72
  by_cases h80 : k < 88
  · exact edgeChunk_sound edgeChunk_80 (by omega) h80
  by_cases h88 : k < 96
  · exact edgeChunk_sound edgeChunk_88 (by omega) h88
  by_cases h96 : k < 104
  · exact edgeChunk_sound edgeChunk_96 (by omega) h96
  by_cases h104 : k < 112
  · exact edgeChunk_sound edgeChunk_104 (by omega) h104
  by_cases h112 : k < 120
  · exact edgeChunk_sound edgeChunk_112 (by omega) h112
  exact edgeChunk_sound edgeChunk_120 (by omega) (by omega)
end UlamGrowth
