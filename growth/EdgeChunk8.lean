import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_512 : checkEdgeChunk 512 8 = true := by decide +kernel
theorem edgeChunk_520 : checkEdgeChunk 520 8 = true := by decide +kernel
theorem edgeChunk_528 : checkEdgeChunk 528 8 = true := by decide +kernel
theorem edgeChunk_536 : checkEdgeChunk 536 8 = true := by decide +kernel
theorem edgeChunk_544 : checkEdgeChunk 544 8 = true := by decide +kernel
theorem edgeChunk_552 : checkEdgeChunk 552 8 = true := by decide +kernel
theorem edgeChunk_560 : checkEdgeChunk 560 8 = true := by decide +kernel
theorem edgeChunk_568 : checkEdgeChunk 568 8 = true := by decide +kernel
theorem edgeBlock8 (k : Nat) (hlo : 512 ≤ k) (hhi : k < 576) : checkEdgesAt k = true := by
  by_cases h512 : k < 520
  · exact edgeChunk_sound edgeChunk_512 (by omega) h512
  by_cases h520 : k < 528
  · exact edgeChunk_sound edgeChunk_520 (by omega) h520
  by_cases h528 : k < 536
  · exact edgeChunk_sound edgeChunk_528 (by omega) h528
  by_cases h536 : k < 544
  · exact edgeChunk_sound edgeChunk_536 (by omega) h536
  by_cases h544 : k < 552
  · exact edgeChunk_sound edgeChunk_544 (by omega) h544
  by_cases h552 : k < 560
  · exact edgeChunk_sound edgeChunk_552 (by omega) h552
  by_cases h560 : k < 568
  · exact edgeChunk_sound edgeChunk_560 (by omega) h560
  exact edgeChunk_sound edgeChunk_568 (by omega) (by omega)
end UlamGrowth
