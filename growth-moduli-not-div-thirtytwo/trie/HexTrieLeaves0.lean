import HexTrieSelect
namespace UlamGrowth.OddHex
theorem leaf0_0 : LeafOK 0 0 := by decide +kernel
theorem leaf0_2 : LeafOK 0 2 := by decide +kernel
theorem leaf0_3 : LeafOK 0 3 := by decide +kernel
theorem leaf0_5 : LeafOK 0 5 := by decide +kernel
theorem leaf0_6 : LeafOK 0 6 := by decide +kernel
theorem leaf0_8 : LeafOK 0 8 := by decide +kernel
theorem leaf0_9 : LeafOK 0 9 := by decide +kernel
theorem leaf0_11 : LeafOK 0 11 := by decide +kernel
theorem leaf0_12 : LeafOK 0 12 := by decide +kernel
theorem leaf0_14 : LeafOK 0 14 := by decide +kernel
theorem leaf0_15 : LeafOK 0 15 := by decide +kernel
theorem leaf0_17 : LeafOK 0 17 := by decide +kernel
theorem leaf0_18 : LeafOK 0 18 := by decide +kernel
theorem leaf0_20 : LeafOK 0 20 := by decide +kernel
theorem leaf0_21 : LeafOK 0 21 := by decide +kernel
theorem leaf0_23 : LeafOK 0 23 := by decide +kernel
theorem leaf0_24 : LeafOK 0 24 := by decide +kernel
theorem leaf0_26 : LeafOK 0 26 := by decide +kernel
theorem leaf0_27 : LeafOK 0 27 := by decide +kernel
theorem leaf0_29 : LeafOK 0 29 := by decide +kernel
theorem leaf0_30 : LeafOK 0 30 := by decide +kernel
theorem leaf0_32 : LeafOK 0 32 := by decide +kernel
theorem leaf0_33 : LeafOK 0 33 := by decide +kernel
theorem leaf0_35 : LeafOK 0 35 := by decide +kernel
theorem leaf0_36 : LeafOK 0 36 := by decide +kernel
theorem leaf0_38 : LeafOK 0 38 := by decide +kernel
theorem leaf0_39 : LeafOK 0 39 := by decide +kernel
theorem leaf0_41 : LeafOK 0 41 := by decide +kernel
theorem leaf0_42 : LeafOK 0 42 := by decide +kernel
theorem leaf0_44 : LeafOK 0 44 := by decide +kernel
theorem leaf0_45 : LeafOK 0 45 := by decide +kernel
theorem leaf0_47 : LeafOK 0 47 := by decide +kernel
theorem validatedLeaves0 (r : Fin 48) (hr : covered r.val=true) : LeafOK 0 r.val := by
  have hc : r.val ∈ selected := by simpa [covered] using hr
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31 <;> simp only [*]
  · exact leaf0_0
  · exact leaf0_2
  · exact leaf0_3
  · exact leaf0_5
  · exact leaf0_6
  · exact leaf0_8
  · exact leaf0_9
  · exact leaf0_11
  · exact leaf0_12
  · exact leaf0_14
  · exact leaf0_15
  · exact leaf0_17
  · exact leaf0_18
  · exact leaf0_20
  · exact leaf0_21
  · exact leaf0_23
  · exact leaf0_24
  · exact leaf0_26
  · exact leaf0_27
  · exact leaf0_29
  · exact leaf0_30
  · exact leaf0_32
  · exact leaf0_33
  · exact leaf0_35
  · exact leaf0_36
  · exact leaf0_38
  · exact leaf0_39
  · exact leaf0_41
  · exact leaf0_42
  · exact leaf0_44
  · exact leaf0_45
  · exact leaf0_47
end UlamGrowth.OddHex
