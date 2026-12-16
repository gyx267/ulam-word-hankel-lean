import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_384 : checkEdgeChunk 384 8 = true := by decide +kernel
theorem edgeChunk_392 : checkEdgeChunk 392 8 = true := by decide +kernel
theorem edgeChunk_400 : checkEdgeChunk 400 8 = true := by decide +kernel
theorem edgeChunk_408 : checkEdgeChunk 408 8 = true := by decide +kernel
theorem edgeChunk_416 : checkEdgeChunk 416 8 = true := by decide +kernel
theorem edgeChunk_424 : checkEdgeChunk 424 8 = true := by decide +kernel
theorem edgeChunk_432 : checkEdgeChunk 432 8 = true := by decide +kernel
theorem edgeChunk_440 : checkEdgeChunk 440 8 = true := by decide +kernel
theorem edgeBlock6 (k : Nat) (hlo : 384 ≤ k) (hhi : k < 448) : checkEdgesAt k = true := by
  by_cases h384 : k < 392
  · exact edgeChunk_sound edgeChunk_384 (by omega) h384
  by_cases h392 : k < 400
  · exact edgeChunk_sound edgeChunk_392 (by omega) h392
  by_cases h400 : k < 408
  · exact edgeChunk_sound edgeChunk_400 (by omega) h400
  by_cases h408 : k < 416
  · exact edgeChunk_sound edgeChunk_408 (by omega) h408
  by_cases h416 : k < 424
  · exact edgeChunk_sound edgeChunk_416 (by omega) h416
  by_cases h424 : k < 432
  · exact edgeChunk_sound edgeChunk_424 (by omega) h424
  by_cases h432 : k < 440
  · exact edgeChunk_sound edgeChunk_432 (by omega) h432
  exact edgeChunk_sound edgeChunk_440 (by omega) (by omega)
end UlamGrowth
