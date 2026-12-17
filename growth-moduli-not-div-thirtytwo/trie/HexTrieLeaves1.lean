import HexTrieSelect
namespace UlamGrowth.OddHex
theorem leaf1_0 : LeafOK 1 0 := by decide +kernel
theorem leaf1_2 : LeafOK 1 2 := by decide +kernel
theorem leaf1_3 : LeafOK 1 3 := by decide +kernel
theorem leaf1_5 : LeafOK 1 5 := by decide +kernel
theorem leaf1_6 : LeafOK 1 6 := by decide +kernel
theorem leaf1_8 : LeafOK 1 8 := by decide +kernel
theorem leaf1_9 : LeafOK 1 9 := by decide +kernel
theorem leaf1_11 : LeafOK 1 11 := by decide +kernel
theorem leaf1_12 : LeafOK 1 12 := by decide +kernel
theorem leaf1_14 : LeafOK 1 14 := by decide +kernel
theorem leaf1_15 : LeafOK 1 15 := by decide +kernel
theorem leaf1_17 : LeafOK 1 17 := by decide +kernel
theorem leaf1_18 : LeafOK 1 18 := by decide +kernel
theorem leaf1_20 : LeafOK 1 20 := by decide +kernel
theorem leaf1_21 : LeafOK 1 21 := by decide +kernel
theorem leaf1_23 : LeafOK 1 23 := by decide +kernel
theorem leaf1_24 : LeafOK 1 24 := by decide +kernel
theorem leaf1_26 : LeafOK 1 26 := by decide +kernel
theorem leaf1_27 : LeafOK 1 27 := by decide +kernel
theorem leaf1_29 : LeafOK 1 29 := by decide +kernel
theorem leaf1_30 : LeafOK 1 30 := by decide +kernel
theorem leaf1_32 : LeafOK 1 32 := by decide +kernel
theorem leaf1_33 : LeafOK 1 33 := by decide +kernel
theorem leaf1_35 : LeafOK 1 35 := by decide +kernel
theorem leaf1_36 : LeafOK 1 36 := by decide +kernel
theorem leaf1_38 : LeafOK 1 38 := by decide +kernel
theorem leaf1_39 : LeafOK 1 39 := by decide +kernel
theorem leaf1_41 : LeafOK 1 41 := by decide +kernel
theorem leaf1_42 : LeafOK 1 42 := by decide +kernel
theorem leaf1_44 : LeafOK 1 44 := by decide +kernel
theorem leaf1_45 : LeafOK 1 45 := by decide +kernel
theorem leaf1_47 : LeafOK 1 47 := by decide +kernel
theorem validatedLeaves1 (r : Fin 48) (hr : covered r.val=true) : LeafOK 1 r.val := by
  have hc : r.val ∈ selected := by simpa [covered] using hr
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31 <;> simp only [*]
  · exact leaf1_0
  · exact leaf1_2
  · exact leaf1_3
  · exact leaf1_5
  · exact leaf1_6
  · exact leaf1_8
  · exact leaf1_9
  · exact leaf1_11
  · exact leaf1_12
  · exact leaf1_14
  · exact leaf1_15
  · exact leaf1_17
  · exact leaf1_18
  · exact leaf1_20
  · exact leaf1_21
  · exact leaf1_23
  · exact leaf1_24
  · exact leaf1_26
  · exact leaf1_27
  · exact leaf1_29
  · exact leaf1_30
  · exact leaf1_32
  · exact leaf1_33
  · exact leaf1_35
  · exact leaf1_36
  · exact leaf1_38
  · exact leaf1_39
  · exact leaf1_41
  · exact leaf1_42
  · exact leaf1_44
  · exact leaf1_45
  · exact leaf1_47
end UlamGrowth.OddHex
