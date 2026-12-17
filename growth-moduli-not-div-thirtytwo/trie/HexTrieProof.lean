import HexTrieBlock0
import HexTrieBlock1
import HexTrieBlock2
import HexTrieBlock3
import HexTrieBlock4
import HexTrieBlock5
import HexTrieBlock6
import HexTrieBlock7
import HexTrieBlock8
import HexTrieBlock9
import HexTrieBlock10
import HexTrieBlock11
import HexTrieBlock12
import HexTrieBlock13
import HexTrieBlock14
import HexTrieBlock15
import HexTrieBlock16
import HexTrieBlock17
import HexTrieBlock18
import HexTrieBlock19
import HexTrieBlock20
import HexTrieBlock21
import HexTrieBlock22
import HexTrieBlock23
import HexTrieBlock24
import HexTrieBlock25
import HexTrieBlock26
import HexTrieBlock27
import HexTrieBlock28
import HexTrieBlock29
import HexTrieBlock30
import HexTrieBlock31
import HexTrieBlock32
import HexTrieBlock33
import HexTrieBlock34
namespace UlamGrowth.HexTrie
open TerminalTrie
theorem each (i : Nat) (hpos : 0<i) (hbound : i<bound) : localCheck HexTail.fast 13 get i := by
  change i<420 at hbound
  by_cases h0 : i < 13
  · exact of_decide_eq_true (List.all_eq_true.mp checked0 i (List.mem_range'_1.mpr (by omega)))
  by_cases h1 : i < 25
  · exact of_decide_eq_true (List.all_eq_true.mp checked1 i (List.mem_range'_1.mpr (by omega)))
  by_cases h2 : i < 37
  · exact of_decide_eq_true (List.all_eq_true.mp checked2 i (List.mem_range'_1.mpr (by omega)))
  by_cases h3 : i < 49
  · exact of_decide_eq_true (List.all_eq_true.mp checked3 i (List.mem_range'_1.mpr (by omega)))
  by_cases h4 : i < 61
  · exact of_decide_eq_true (List.all_eq_true.mp checked4 i (List.mem_range'_1.mpr (by omega)))
  by_cases h5 : i < 73
  · exact of_decide_eq_true (List.all_eq_true.mp checked5 i (List.mem_range'_1.mpr (by omega)))
  by_cases h6 : i < 85
  · exact of_decide_eq_true (List.all_eq_true.mp checked6 i (List.mem_range'_1.mpr (by omega)))
  by_cases h7 : i < 97
  · exact of_decide_eq_true (List.all_eq_true.mp checked7 i (List.mem_range'_1.mpr (by omega)))
  by_cases h8 : i < 109
  · exact of_decide_eq_true (List.all_eq_true.mp checked8 i (List.mem_range'_1.mpr (by omega)))
  by_cases h9 : i < 121
  · exact of_decide_eq_true (List.all_eq_true.mp checked9 i (List.mem_range'_1.mpr (by omega)))
  by_cases h10 : i < 133
  · exact of_decide_eq_true (List.all_eq_true.mp checked10 i (List.mem_range'_1.mpr (by omega)))
  by_cases h11 : i < 145
  · exact of_decide_eq_true (List.all_eq_true.mp checked11 i (List.mem_range'_1.mpr (by omega)))
  by_cases h12 : i < 157
  · exact of_decide_eq_true (List.all_eq_true.mp checked12 i (List.mem_range'_1.mpr (by omega)))
  by_cases h13 : i < 169
  · exact of_decide_eq_true (List.all_eq_true.mp checked13 i (List.mem_range'_1.mpr (by omega)))
  by_cases h14 : i < 181
  · exact of_decide_eq_true (List.all_eq_true.mp checked14 i (List.mem_range'_1.mpr (by omega)))
  by_cases h15 : i < 193
  · exact of_decide_eq_true (List.all_eq_true.mp checked15 i (List.mem_range'_1.mpr (by omega)))
  by_cases h16 : i < 205
  · exact of_decide_eq_true (List.all_eq_true.mp checked16 i (List.mem_range'_1.mpr (by omega)))
  by_cases h17 : i < 217
  · exact of_decide_eq_true (List.all_eq_true.mp checked17 i (List.mem_range'_1.mpr (by omega)))
  by_cases h18 : i < 229
  · exact of_decide_eq_true (List.all_eq_true.mp checked18 i (List.mem_range'_1.mpr (by omega)))
  by_cases h19 : i < 241
  · exact of_decide_eq_true (List.all_eq_true.mp checked19 i (List.mem_range'_1.mpr (by omega)))
  by_cases h20 : i < 253
  · exact of_decide_eq_true (List.all_eq_true.mp checked20 i (List.mem_range'_1.mpr (by omega)))
  by_cases h21 : i < 265
  · exact of_decide_eq_true (List.all_eq_true.mp checked21 i (List.mem_range'_1.mpr (by omega)))
  by_cases h22 : i < 277
  · exact of_decide_eq_true (List.all_eq_true.mp checked22 i (List.mem_range'_1.mpr (by omega)))
  by_cases h23 : i < 289
  · exact of_decide_eq_true (List.all_eq_true.mp checked23 i (List.mem_range'_1.mpr (by omega)))
  by_cases h24 : i < 301
  · exact of_decide_eq_true (List.all_eq_true.mp checked24 i (List.mem_range'_1.mpr (by omega)))
  by_cases h25 : i < 313
  · exact of_decide_eq_true (List.all_eq_true.mp checked25 i (List.mem_range'_1.mpr (by omega)))
  by_cases h26 : i < 325
  · exact of_decide_eq_true (List.all_eq_true.mp checked26 i (List.mem_range'_1.mpr (by omega)))
  by_cases h27 : i < 337
  · exact of_decide_eq_true (List.all_eq_true.mp checked27 i (List.mem_range'_1.mpr (by omega)))
  by_cases h28 : i < 349
  · exact of_decide_eq_true (List.all_eq_true.mp checked28 i (List.mem_range'_1.mpr (by omega)))
  by_cases h29 : i < 361
  · exact of_decide_eq_true (List.all_eq_true.mp checked29 i (List.mem_range'_1.mpr (by omega)))
  by_cases h30 : i < 373
  · exact of_decide_eq_true (List.all_eq_true.mp checked30 i (List.mem_range'_1.mpr (by omega)))
  by_cases h31 : i < 385
  · exact of_decide_eq_true (List.all_eq_true.mp checked31 i (List.mem_range'_1.mpr (by omega)))
  by_cases h32 : i < 397
  · exact of_decide_eq_true (List.all_eq_true.mp checked32 i (List.mem_range'_1.mpr (by omega)))
  by_cases h33 : i < 409
  · exact of_decide_eq_true (List.all_eq_true.mp checked33 i (List.mem_range'_1.mpr (by omega)))
  exact of_decide_eq_true (List.all_eq_true.mp checked34 i (List.mem_range'_1.mpr (by omega)))
theorem node_root : (get 0).path=[] ∧ (get 0).target=Odd.s0 := by decide +kernel

theorem state_at (i : Nat) (hi : i<bound) :
    followWith HexTail.fast 13 Odd.s0 (get i).path=some (get i).target :=
  TerminalTrie.sound HexTail.fast 13 bound Odd.s0 get node_root each i hi

#print axioms state_at
end UlamGrowth.HexTrie
