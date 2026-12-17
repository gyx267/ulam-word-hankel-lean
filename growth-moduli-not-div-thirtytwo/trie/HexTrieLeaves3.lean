import HexTrieSelect
namespace UlamGrowth.OddHex
theorem leaf3_0 : LeafOK 3 0 := by decide +kernel
theorem leaf3_2 : LeafOK 3 2 := by decide +kernel
theorem leaf3_3 : LeafOK 3 3 := by decide +kernel
theorem leaf3_5 : LeafOK 3 5 := by decide +kernel
theorem leaf3_6 : LeafOK 3 6 := by decide +kernel
theorem leaf3_8 : LeafOK 3 8 := by decide +kernel
theorem leaf3_9 : LeafOK 3 9 := by decide +kernel
theorem leaf3_11 : LeafOK 3 11 := by decide +kernel
theorem leaf3_12 : LeafOK 3 12 := by decide +kernel
theorem leaf3_14 : LeafOK 3 14 := by decide +kernel
theorem leaf3_15 : LeafOK 3 15 := by decide +kernel
theorem leaf3_17 : LeafOK 3 17 := by decide +kernel
theorem leaf3_18 : LeafOK 3 18 := by decide +kernel
theorem leaf3_20 : LeafOK 3 20 := by decide +kernel
theorem leaf3_21 : LeafOK 3 21 := by decide +kernel
theorem leaf3_23 : LeafOK 3 23 := by decide +kernel
theorem leaf3_24 : LeafOK 3 24 := by decide +kernel
theorem leaf3_26 : LeafOK 3 26 := by decide +kernel
theorem leaf3_27 : LeafOK 3 27 := by decide +kernel
theorem leaf3_29 : LeafOK 3 29 := by decide +kernel
theorem leaf3_30 : LeafOK 3 30 := by decide +kernel
theorem leaf3_32 : LeafOK 3 32 := by decide +kernel
theorem leaf3_33 : LeafOK 3 33 := by decide +kernel
theorem leaf3_35 : LeafOK 3 35 := by decide +kernel
theorem leaf3_36 : LeafOK 3 36 := by decide +kernel
theorem leaf3_38 : LeafOK 3 38 := by decide +kernel
theorem leaf3_39 : LeafOK 3 39 := by decide +kernel
theorem leaf3_41 : LeafOK 3 41 := by decide +kernel
theorem leaf3_42 : LeafOK 3 42 := by decide +kernel
theorem leaf3_44 : LeafOK 3 44 := by decide +kernel
theorem leaf3_45 : LeafOK 3 45 := by decide +kernel
theorem leaf3_47 : LeafOK 3 47 := by decide +kernel
theorem validatedLeaves3 (r : Fin 48) (hr : covered r.val=true) : LeafOK 3 r.val := by
  have hc : r.val ∈ selected := by simpa [covered] using hr
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31 <;> simp only [*]
  · exact leaf3_0
  · exact leaf3_2
  · exact leaf3_3
  · exact leaf3_5
  · exact leaf3_6
  · exact leaf3_8
  · exact leaf3_9
  · exact leaf3_11
  · exact leaf3_12
  · exact leaf3_14
  · exact leaf3_15
  · exact leaf3_17
  · exact leaf3_18
  · exact leaf3_20
  · exact leaf3_21
  · exact leaf3_23
  · exact leaf3_24
  · exact leaf3_26
  · exact leaf3_27
  · exact leaf3_29
  · exact leaf3_30
  · exact leaf3_32
  · exact leaf3_33
  · exact leaf3_35
  · exact leaf3_36
  · exact leaf3_38
  · exact leaf3_39
  · exact leaf3_41
  · exact leaf3_42
  · exact leaf3_44
  · exact leaf3_45
  · exact leaf3_47
end UlamGrowth.OddHex
