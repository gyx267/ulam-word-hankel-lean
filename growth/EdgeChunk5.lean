import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_320 : checkEdgeChunk 320 8 = true := by decide +kernel
theorem edgeChunk_328 : checkEdgeChunk 328 8 = true := by decide +kernel
theorem edgeChunk_336 : checkEdgeChunk 336 8 = true := by decide +kernel
theorem edgeChunk_344 : checkEdgeChunk 344 8 = true := by decide +kernel
theorem edgeChunk_352 : checkEdgeChunk 352 8 = true := by decide +kernel
theorem edgeChunk_360 : checkEdgeChunk 360 8 = true := by decide +kernel
theorem edgeChunk_368 : checkEdgeChunk 368 8 = true := by decide +kernel
theorem edgeChunk_376 : checkEdgeChunk 376 8 = true := by decide +kernel
theorem edgeBlock5 (k : Nat) (hlo : 320 ≤ k) (hhi : k < 384) : checkEdgesAt k = true := by
  by_cases h320 : k < 328
  · exact edgeChunk_sound edgeChunk_320 (by omega) h320
  by_cases h328 : k < 336
  · exact edgeChunk_sound edgeChunk_328 (by omega) h328
  by_cases h336 : k < 344
  · exact edgeChunk_sound edgeChunk_336 (by omega) h336
  by_cases h344 : k < 352
  · exact edgeChunk_sound edgeChunk_344 (by omega) h344
  by_cases h352 : k < 360
  · exact edgeChunk_sound edgeChunk_352 (by omega) h352
  by_cases h360 : k < 368
  · exact edgeChunk_sound edgeChunk_360 (by omega) h360
  by_cases h368 : k < 376
  · exact edgeChunk_sound edgeChunk_368 (by omega) h368
  exact edgeChunk_sound edgeChunk_376 (by omega) (by omega)
end UlamGrowth
