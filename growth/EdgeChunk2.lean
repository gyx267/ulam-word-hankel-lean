import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_128 : checkEdgeChunk 128 8 = true := by decide +kernel
theorem edgeChunk_136 : checkEdgeChunk 136 8 = true := by decide +kernel
theorem edgeChunk_144 : checkEdgeChunk 144 8 = true := by decide +kernel
theorem edgeChunk_152 : checkEdgeChunk 152 8 = true := by decide +kernel
theorem edgeChunk_160 : checkEdgeChunk 160 8 = true := by decide +kernel
theorem edgeChunk_168 : checkEdgeChunk 168 8 = true := by decide +kernel
theorem edgeChunk_176 : checkEdgeChunk 176 8 = true := by decide +kernel
theorem edgeChunk_184 : checkEdgeChunk 184 8 = true := by decide +kernel
theorem edgeBlock2 (k : Nat) (hlo : 128 ≤ k) (hhi : k < 192) : checkEdgesAt k = true := by
  by_cases h128 : k < 136
  · exact edgeChunk_sound edgeChunk_128 (by omega) h128
  by_cases h136 : k < 144
  · exact edgeChunk_sound edgeChunk_136 (by omega) h136
  by_cases h144 : k < 152
  · exact edgeChunk_sound edgeChunk_144 (by omega) h144
  by_cases h152 : k < 160
  · exact edgeChunk_sound edgeChunk_152 (by omega) h152
  by_cases h160 : k < 168
  · exact edgeChunk_sound edgeChunk_160 (by omega) h160
  by_cases h168 : k < 176
  · exact edgeChunk_sound edgeChunk_168 (by omega) h168
  by_cases h176 : k < 184
  · exact edgeChunk_sound edgeChunk_176 (by omega) h176
  exact edgeChunk_sound edgeChunk_184 (by omega) (by omega)
end UlamGrowth
