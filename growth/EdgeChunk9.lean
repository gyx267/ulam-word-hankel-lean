import EdgeChunkBase
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem edgeChunk_576 : checkEdgeChunk 576 8 = true := by decide +kernel
theorem edgeChunk_584 : checkEdgeChunk 584 8 = true := by decide +kernel
theorem edgeChunk_592 : checkEdgeChunk 592 8 = true := by decide +kernel
theorem edgeChunk_600 : checkEdgeChunk 600 8 = true := by decide +kernel
theorem edgeChunk_608 : checkEdgeChunk 608 8 = true := by decide +kernel
theorem edgeChunk_616 : checkEdgeChunk 616 8 = true := by decide +kernel
theorem edgeChunk_624 : checkEdgeChunk 624 8 = true := by decide +kernel
theorem edgeChunk_632 : checkEdgeChunk 632 6 = true := by decide +kernel
theorem edgeBlock9 (k : Nat) (hlo : 576 ≤ k) (hhi : k < 638) : checkEdgesAt k = true := by
  by_cases h576 : k < 584
  · exact edgeChunk_sound edgeChunk_576 (by omega) h576
  by_cases h584 : k < 592
  · exact edgeChunk_sound edgeChunk_584 (by omega) h584
  by_cases h592 : k < 600
  · exact edgeChunk_sound edgeChunk_592 (by omega) h592
  by_cases h600 : k < 608
  · exact edgeChunk_sound edgeChunk_600 (by omega) h600
  by_cases h608 : k < 616
  · exact edgeChunk_sound edgeChunk_608 (by omega) h608
  by_cases h616 : k < 624
  · exact edgeChunk_sound edgeChunk_616 (by omega) h616
  by_cases h624 : k < 632
  · exact edgeChunk_sound edgeChunk_624 (by omega) h624
  exact edgeChunk_sound edgeChunk_632 (by omega) (by omega)
end UlamGrowth
