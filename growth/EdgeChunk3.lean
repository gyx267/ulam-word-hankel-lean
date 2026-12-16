import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_192 : checkEdgeChunk 192 8 = true := by decide +kernel
theorem edgeChunk_200 : checkEdgeChunk 200 8 = true := by decide +kernel
theorem edgeChunk_208 : checkEdgeChunk 208 8 = true := by decide +kernel
theorem edgeChunk_216 : checkEdgeChunk 216 8 = true := by decide +kernel
theorem edgeChunk_224 : checkEdgeChunk 224 8 = true := by decide +kernel
theorem edgeChunk_232 : checkEdgeChunk 232 8 = true := by decide +kernel
theorem edgeChunk_240 : checkEdgeChunk 240 8 = true := by decide +kernel
theorem edgeChunk_248 : checkEdgeChunk 248 8 = true := by decide +kernel
theorem edgeBlock3 (k : Nat) (hlo : 192 ≤ k) (hhi : k < 256) : checkEdgesAt k = true := by
  by_cases h192 : k < 200
  · exact edgeChunk_sound edgeChunk_192 (by omega) h192
  by_cases h200 : k < 208
  · exact edgeChunk_sound edgeChunk_200 (by omega) h200
  by_cases h208 : k < 216
  · exact edgeChunk_sound edgeChunk_208 (by omega) h208
  by_cases h216 : k < 224
  · exact edgeChunk_sound edgeChunk_216 (by omega) h216
  by_cases h224 : k < 232
  · exact edgeChunk_sound edgeChunk_224 (by omega) h224
  by_cases h232 : k < 240
  · exact edgeChunk_sound edgeChunk_232 (by omega) h232
  by_cases h240 : k < 248
  · exact edgeChunk_sound edgeChunk_240 (by omega) h240
  exact edgeChunk_sound edgeChunk_248 (by omega) (by omega)
end UlamGrowth
