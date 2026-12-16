import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_448 : checkEdgeChunk 448 8 = true := by decide +kernel
theorem edgeChunk_456 : checkEdgeChunk 456 8 = true := by decide +kernel
theorem edgeChunk_464 : checkEdgeChunk 464 8 = true := by decide +kernel
theorem edgeChunk_472 : checkEdgeChunk 472 8 = true := by decide +kernel
theorem edgeChunk_480 : checkEdgeChunk 480 8 = true := by decide +kernel
theorem edgeChunk_488 : checkEdgeChunk 488 8 = true := by decide +kernel
theorem edgeChunk_496 : checkEdgeChunk 496 8 = true := by decide +kernel
theorem edgeChunk_504 : checkEdgeChunk 504 8 = true := by decide +kernel
theorem edgeBlock7 (k : Nat) (hlo : 448 ≤ k) (hhi : k < 512) : checkEdgesAt k = true := by
  by_cases h448 : k < 456
  · exact edgeChunk_sound edgeChunk_448 (by omega) h448
  by_cases h456 : k < 464
  · exact edgeChunk_sound edgeChunk_456 (by omega) h456
  by_cases h464 : k < 472
  · exact edgeChunk_sound edgeChunk_464 (by omega) h464
  by_cases h472 : k < 480
  · exact edgeChunk_sound edgeChunk_472 (by omega) h472
  by_cases h480 : k < 488
  · exact edgeChunk_sound edgeChunk_480 (by omega) h480
  by_cases h488 : k < 496
  · exact edgeChunk_sound edgeChunk_488 (by omega) h488
  by_cases h496 : k < 504
  · exact edgeChunk_sound edgeChunk_496 (by omega) h496
  exact edgeChunk_sound edgeChunk_504 (by omega) (by omega)
end UlamGrowth
