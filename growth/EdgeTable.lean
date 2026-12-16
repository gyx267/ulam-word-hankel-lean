import EdgeChunk0
import EdgeChunk1
import EdgeChunk2
import EdgeChunk3
import EdgeChunk4
import EdgeChunk5
import EdgeChunk6
import EdgeChunk7
import EdgeChunk8
import EdgeChunk9
namespace UlamGrowth
open UlamWeightedSCC
theorem finiteEdges (k : Nat) (hk : k < size) : checkEdgesAt k = true := by
  change k < 638 at hk
  by_cases h0 : k < 64
  · exact edgeBlock0 k (by omega) h0
  by_cases h1 : k < 128
  · exact edgeBlock1 k (by omega) h1
  by_cases h2 : k < 192
  · exact edgeBlock2 k (by omega) h2
  by_cases h3 : k < 256
  · exact edgeBlock3 k (by omega) h3
  by_cases h4 : k < 320
  · exact edgeBlock4 k (by omega) h4
  by_cases h5 : k < 384
  · exact edgeBlock5 k (by omega) h5
  by_cases h6 : k < 448
  · exact edgeBlock6 k (by omega) h6
  by_cases h7 : k < 512
  · exact edgeBlock7 k (by omega) h7
  by_cases h8 : k < 576
  · exact edgeBlock8 k (by omega) h8
  exact edgeBlock9 k (by omega) (by omega)
theorem edge_sound (hf : fast = ulam) (i j : Nat) (hi : i < size) (b : Bool)
    (he : (b,j) ∈ (row i).edges) : step 13 (decode (row i).bits) b = some (decode (row j).bits) := by
  have h := List.all_eq_true.mp (finiteEdges i hi) (b,j) he
  have hh := of_decide_eq_true h
  rwa [hf] at hh

#print axioms edge_sound
end UlamGrowth

