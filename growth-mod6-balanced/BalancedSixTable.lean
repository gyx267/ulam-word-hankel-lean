import BalancedSixChunk0
import BalancedSixChunk1
import BalancedSixChunk2
import BalancedSixChunk3
import BalancedSixChunk4
import BalancedSixChunk5
import BalancedSixChunk6
import BalancedSixChunk7
import BalancedSixChunk8
import BalancedSixChunk9
import BalancedSixChunk10
import BalancedSixChunk11
import BalancedSixChunk12
import BalancedSixChunk13
import BalancedSixChunk14
import BalancedSixChunk15
import BalancedSixChunk16
open UlamGrowth
namespace UlamGrowth.BalancedSix
theorem tableChecked (i : Nat) (hi : i < 2138) : checkTruth tab i = true := by
  by_cases h0 : i < 32
  · exact List.all_eq_true.mp chunk0 i (List.mem_range'_1.mpr (by omega))
  by_cases h1 : i < 64
  · exact List.all_eq_true.mp chunk1 i (List.mem_range'_1.mpr (by omega))
  by_cases h2 : i < 96
  · exact List.all_eq_true.mp chunk2 i (List.mem_range'_1.mpr (by omega))
  by_cases h3 : i < 128
  · exact List.all_eq_true.mp chunk3 i (List.mem_range'_1.mpr (by omega))
  by_cases h4 : i < 160
  · exact List.all_eq_true.mp chunk4 i (List.mem_range'_1.mpr (by omega))
  by_cases h5 : i < 192
  · exact List.all_eq_true.mp chunk5 i (List.mem_range'_1.mpr (by omega))
  by_cases h6 : i < 224
  · exact List.all_eq_true.mp chunk6 i (List.mem_range'_1.mpr (by omega))
  by_cases h7 : i < 256
  · exact List.all_eq_true.mp chunk7 i (List.mem_range'_1.mpr (by omega))
  by_cases h8 : i < 288
  · exact List.all_eq_true.mp chunk8 i (List.mem_range'_1.mpr (by omega))
  by_cases h9 : i < 320
  · exact List.all_eq_true.mp chunk9 i (List.mem_range'_1.mpr (by omega))
  by_cases h10 : i < 352
  · exact List.all_eq_true.mp chunk10 i (List.mem_range'_1.mpr (by omega))
  by_cases h11 : i < 384
  · exact List.all_eq_true.mp chunk11 i (List.mem_range'_1.mpr (by omega))
  by_cases h12 : i < 416
  · exact List.all_eq_true.mp chunk12 i (List.mem_range'_1.mpr (by omega))
  by_cases h13 : i < 448
  · exact List.all_eq_true.mp chunk13 i (List.mem_range'_1.mpr (by omega))
  by_cases h14 : i < 480
  · exact List.all_eq_true.mp chunk14 i (List.mem_range'_1.mpr (by omega))
  by_cases h15 : i < 512
  · exact List.all_eq_true.mp chunk15 i (List.mem_range'_1.mpr (by omega))
  by_cases h16 : i < 544
  · exact List.all_eq_true.mp chunk16 i (List.mem_range'_1.mpr (by omega))
  by_cases h17 : i < 576
  · exact List.all_eq_true.mp chunk17 i (List.mem_range'_1.mpr (by omega))
  by_cases h18 : i < 608
  · exact List.all_eq_true.mp chunk18 i (List.mem_range'_1.mpr (by omega))
  by_cases h19 : i < 640
  · exact List.all_eq_true.mp chunk19 i (List.mem_range'_1.mpr (by omega))
  by_cases h20 : i < 672
  · exact List.all_eq_true.mp chunk20 i (List.mem_range'_1.mpr (by omega))
  by_cases h21 : i < 704
  · exact List.all_eq_true.mp chunk21 i (List.mem_range'_1.mpr (by omega))
  by_cases h22 : i < 736
  · exact List.all_eq_true.mp chunk22 i (List.mem_range'_1.mpr (by omega))
  by_cases h23 : i < 768
  · exact List.all_eq_true.mp chunk23 i (List.mem_range'_1.mpr (by omega))
  by_cases h24 : i < 800
  · exact List.all_eq_true.mp chunk24 i (List.mem_range'_1.mpr (by omega))
  by_cases h25 : i < 832
  · exact List.all_eq_true.mp chunk25 i (List.mem_range'_1.mpr (by omega))
  by_cases h26 : i < 864
  · exact List.all_eq_true.mp chunk26 i (List.mem_range'_1.mpr (by omega))
  by_cases h27 : i < 896
  · exact List.all_eq_true.mp chunk27 i (List.mem_range'_1.mpr (by omega))
  by_cases h28 : i < 928
  · exact List.all_eq_true.mp chunk28 i (List.mem_range'_1.mpr (by omega))
  by_cases h29 : i < 960
  · exact List.all_eq_true.mp chunk29 i (List.mem_range'_1.mpr (by omega))
  by_cases h30 : i < 992
  · exact List.all_eq_true.mp chunk30 i (List.mem_range'_1.mpr (by omega))
  by_cases h31 : i < 1024
  · exact List.all_eq_true.mp chunk31 i (List.mem_range'_1.mpr (by omega))
  by_cases h32 : i < 1056
  · exact List.all_eq_true.mp chunk32 i (List.mem_range'_1.mpr (by omega))
  by_cases h33 : i < 1088
  · exact List.all_eq_true.mp chunk33 i (List.mem_range'_1.mpr (by omega))
  by_cases h34 : i < 1120
  · exact List.all_eq_true.mp chunk34 i (List.mem_range'_1.mpr (by omega))
  by_cases h35 : i < 1152
  · exact List.all_eq_true.mp chunk35 i (List.mem_range'_1.mpr (by omega))
  by_cases h36 : i < 1184
  · exact List.all_eq_true.mp chunk36 i (List.mem_range'_1.mpr (by omega))
  by_cases h37 : i < 1216
  · exact List.all_eq_true.mp chunk37 i (List.mem_range'_1.mpr (by omega))
  by_cases h38 : i < 1248
  · exact List.all_eq_true.mp chunk38 i (List.mem_range'_1.mpr (by omega))
  by_cases h39 : i < 1280
  · exact List.all_eq_true.mp chunk39 i (List.mem_range'_1.mpr (by omega))
  by_cases h40 : i < 1312
  · exact List.all_eq_true.mp chunk40 i (List.mem_range'_1.mpr (by omega))
  by_cases h41 : i < 1344
  · exact List.all_eq_true.mp chunk41 i (List.mem_range'_1.mpr (by omega))
  by_cases h42 : i < 1376
  · exact List.all_eq_true.mp chunk42 i (List.mem_range'_1.mpr (by omega))
  by_cases h43 : i < 1408
  · exact List.all_eq_true.mp chunk43 i (List.mem_range'_1.mpr (by omega))
  by_cases h44 : i < 1440
  · exact List.all_eq_true.mp chunk44 i (List.mem_range'_1.mpr (by omega))
  by_cases h45 : i < 1472
  · exact List.all_eq_true.mp chunk45 i (List.mem_range'_1.mpr (by omega))
  by_cases h46 : i < 1504
  · exact List.all_eq_true.mp chunk46 i (List.mem_range'_1.mpr (by omega))
  by_cases h47 : i < 1536
  · exact List.all_eq_true.mp chunk47 i (List.mem_range'_1.mpr (by omega))
  by_cases h48 : i < 1568
  · exact List.all_eq_true.mp chunk48 i (List.mem_range'_1.mpr (by omega))
  by_cases h49 : i < 1600
  · exact List.all_eq_true.mp chunk49 i (List.mem_range'_1.mpr (by omega))
  by_cases h50 : i < 1632
  · exact List.all_eq_true.mp chunk50 i (List.mem_range'_1.mpr (by omega))
  by_cases h51 : i < 1664
  · exact List.all_eq_true.mp chunk51 i (List.mem_range'_1.mpr (by omega))
  by_cases h52 : i < 1696
  · exact List.all_eq_true.mp chunk52 i (List.mem_range'_1.mpr (by omega))
  by_cases h53 : i < 1728
  · exact List.all_eq_true.mp chunk53 i (List.mem_range'_1.mpr (by omega))
  by_cases h54 : i < 1760
  · exact List.all_eq_true.mp chunk54 i (List.mem_range'_1.mpr (by omega))
  by_cases h55 : i < 1792
  · exact List.all_eq_true.mp chunk55 i (List.mem_range'_1.mpr (by omega))
  by_cases h56 : i < 1824
  · exact List.all_eq_true.mp chunk56 i (List.mem_range'_1.mpr (by omega))
  by_cases h57 : i < 1856
  · exact List.all_eq_true.mp chunk57 i (List.mem_range'_1.mpr (by omega))
  by_cases h58 : i < 1888
  · exact List.all_eq_true.mp chunk58 i (List.mem_range'_1.mpr (by omega))
  by_cases h59 : i < 1920
  · exact List.all_eq_true.mp chunk59 i (List.mem_range'_1.mpr (by omega))
  by_cases h60 : i < 1952
  · exact List.all_eq_true.mp chunk60 i (List.mem_range'_1.mpr (by omega))
  by_cases h61 : i < 1984
  · exact List.all_eq_true.mp chunk61 i (List.mem_range'_1.mpr (by omega))
  by_cases h62 : i < 2016
  · exact List.all_eq_true.mp chunk62 i (List.mem_range'_1.mpr (by omega))
  by_cases h63 : i < 2048
  · exact List.all_eq_true.mp chunk63 i (List.mem_range'_1.mpr (by omega))
  by_cases h64 : i < 2080
  · exact List.all_eq_true.mp chunk64 i (List.mem_range'_1.mpr (by omega))
  by_cases h65 : i < 2112
  · exact List.all_eq_true.mp chunk65 i (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp chunk66 i (List.mem_range'_1.mpr (by omega))
theorem fast_eq : fast = ulam := lookupTruth_eq tab 2138 tableChecked addr
end UlamGrowth.BalancedSix
