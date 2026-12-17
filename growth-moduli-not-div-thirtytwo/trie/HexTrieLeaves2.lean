import HexTrieSelect
namespace UlamGrowth.OddHex
theorem leaf2_0 : LeafOK 2 0 := by decide +kernel
theorem leaf2_2 : LeafOK 2 2 := by decide +kernel
theorem leaf2_3 : LeafOK 2 3 := by decide +kernel
theorem leaf2_5 : LeafOK 2 5 := by decide +kernel
theorem leaf2_6 : LeafOK 2 6 := by decide +kernel
theorem leaf2_8 : LeafOK 2 8 := by decide +kernel
theorem leaf2_9 : LeafOK 2 9 := by decide +kernel
theorem leaf2_11 : LeafOK 2 11 := by decide +kernel
theorem leaf2_12 : LeafOK 2 12 := by decide +kernel
theorem leaf2_14 : LeafOK 2 14 := by decide +kernel
theorem leaf2_15 : LeafOK 2 15 := by decide +kernel
theorem leaf2_17 : LeafOK 2 17 := by decide +kernel
theorem leaf2_18 : LeafOK 2 18 := by decide +kernel
theorem leaf2_20 : LeafOK 2 20 := by decide +kernel
theorem leaf2_21 : LeafOK 2 21 := by decide +kernel
theorem leaf2_23 : LeafOK 2 23 := by decide +kernel
theorem leaf2_24 : LeafOK 2 24 := by decide +kernel
theorem leaf2_26 : LeafOK 2 26 := by decide +kernel
theorem leaf2_27 : LeafOK 2 27 := by decide +kernel
theorem leaf2_29 : LeafOK 2 29 := by decide +kernel
theorem leaf2_30 : LeafOK 2 30 := by decide +kernel
theorem leaf2_32 : LeafOK 2 32 := by decide +kernel
theorem leaf2_33 : LeafOK 2 33 := by decide +kernel
theorem leaf2_35 : LeafOK 2 35 := by decide +kernel
theorem leaf2_36 : LeafOK 2 36 := by decide +kernel
theorem leaf2_38 : LeafOK 2 38 := by decide +kernel
theorem leaf2_39 : LeafOK 2 39 := by decide +kernel
theorem leaf2_41 : LeafOK 2 41 := by decide +kernel
theorem leaf2_42 : LeafOK 2 42 := by decide +kernel
theorem leaf2_44 : LeafOK 2 44 := by decide +kernel
theorem leaf2_45 : LeafOK 2 45 := by decide +kernel
theorem leaf2_47 : LeafOK 2 47 := by decide +kernel
theorem validatedLeaves2 (r : Fin 48) (hr : covered r.val=true) : LeafOK 2 r.val := by
  have hc : r.val ∈ selected := by simpa [covered] using hr
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31 <;> simp only [*]
  · exact leaf2_0
  · exact leaf2_2
  · exact leaf2_3
  · exact leaf2_5
  · exact leaf2_6
  · exact leaf2_8
  · exact leaf2_9
  · exact leaf2_11
  · exact leaf2_12
  · exact leaf2_14
  · exact leaf2_15
  · exact leaf2_17
  · exact leaf2_18
  · exact leaf2_20
  · exact leaf2_21
  · exact leaf2_23
  · exact leaf2_24
  · exact leaf2_26
  · exact leaf2_27
  · exact leaf2_29
  · exact leaf2_30
  · exact leaf2_32
  · exact leaf2_33
  · exact leaf2_35
  · exact leaf2_36
  · exact leaf2_38
  · exact leaf2_39
  · exact leaf2_41
  · exact leaf2_42
  · exact leaf2_44
  · exact leaf2_45
  · exact leaf2_47
end UlamGrowth.OddHex
