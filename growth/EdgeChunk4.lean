import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_256 : checkEdgeChunk 256 8 = true := by decide +kernel
theorem edgeChunk_264 : checkEdgeChunk 264 8 = true := by decide +kernel
theorem edgeChunk_272 : checkEdgeChunk 272 8 = true := by decide +kernel
theorem edgeChunk_280 : checkEdgeChunk 280 8 = true := by decide +kernel
theorem edgeChunk_288 : checkEdgeChunk 288 8 = true := by decide +kernel
theorem edgeChunk_296 : checkEdgeChunk 296 8 = true := by decide +kernel
theorem edgeChunk_304 : checkEdgeChunk 304 8 = true := by decide +kernel
theorem edgeChunk_312 : checkEdgeChunk 312 8 = true := by decide +kernel
theorem edgeBlock4 (k : Nat) (hlo : 256 ≤ k) (hhi : k < 320) : checkEdgesAt k = true := by
  by_cases h256 : k < 264
  · exact edgeChunk_sound edgeChunk_256 (by omega) h256
  by_cases h264 : k < 272
  · exact edgeChunk_sound edgeChunk_264 (by omega) h264
  by_cases h272 : k < 280
  · exact edgeChunk_sound edgeChunk_272 (by omega) h272
  by_cases h280 : k < 288
  · exact edgeChunk_sound edgeChunk_280 (by omega) h280
  by_cases h288 : k < 296
  · exact edgeChunk_sound edgeChunk_288 (by omega) h288
  by_cases h296 : k < 304
  · exact edgeChunk_sound edgeChunk_296 (by omega) h296
  by_cases h304 : k < 312
  · exact edgeChunk_sound edgeChunk_304 (by omega) h304
  exact edgeChunk_sound edgeChunk_312 (by omega) (by omega)
end UlamGrowth
