import NumericChunk0
import NumericChunk1
import NumericChunk2
import NumericChunk3
import NumericChunk4
import NumericChunk5
import NumericChunk6
import NumericChunk7
import NumericChunk8
import NumericChunk9
import NumericChunk10
import NumericChunk11
import NumericChunk12
import NumericChunk13
import NumericChunk14
import NumericChunk15
import NumericChunk16
import NumericChunk17
import NumericChunk18
import NumericChunk19
import NumericChunk20
import NumericChunk21
import NumericChunk22
import NumericChunk23
import NumericChunk24
import NumericChunk25
import NumericChunk26
import NumericChunk27
import NumericChunk28
import NumericChunk29
import NumericChunk30
import NumericChunk31
import NumericChunk32
import NumericChunk33
import NumericChunk34
import NumericChunk35
import NumericChunk36
import NumericChunk37
import NumericChunk38
import NumericChunk39
import NumericChunk40
import NumericChunk41
namespace UlamGrowth
theorem numericTableOk (k : Nat) (hk : k < truthSize) : numCheck k = true := by
  change k < 5359 at hk
  by_cases h0 : k < 128
  · exact chunkBlock0 k (by omega) h0
  by_cases h1 : k < 256
  · exact chunkBlock1 k (by omega) h1
  by_cases h2 : k < 384
  · exact chunkBlock2 k (by omega) h2
  by_cases h3 : k < 512
  · exact chunkBlock3 k (by omega) h3
  by_cases h4 : k < 640
  · exact chunkBlock4 k (by omega) h4
  by_cases h5 : k < 768
  · exact chunkBlock5 k (by omega) h5
  by_cases h6 : k < 896
  · exact chunkBlock6 k (by omega) h6
  by_cases h7 : k < 1024
  · exact chunkBlock7 k (by omega) h7
  by_cases h8 : k < 1152
  · exact chunkBlock8 k (by omega) h8
  by_cases h9 : k < 1280
  · exact chunkBlock9 k (by omega) h9
  by_cases h10 : k < 1408
  · exact chunkBlock10 k (by omega) h10
  by_cases h11 : k < 1536
  · exact chunkBlock11 k (by omega) h11
  by_cases h12 : k < 1664
  · exact chunkBlock12 k (by omega) h12
  by_cases h13 : k < 1792
  · exact chunkBlock13 k (by omega) h13
  by_cases h14 : k < 1920
  · exact chunkBlock14 k (by omega) h14
  by_cases h15 : k < 2048
  · exact chunkBlock15 k (by omega) h15
  by_cases h16 : k < 2176
  · exact chunkBlock16 k (by omega) h16
  by_cases h17 : k < 2304
  · exact chunkBlock17 k (by omega) h17
  by_cases h18 : k < 2432
  · exact chunkBlock18 k (by omega) h18
  by_cases h19 : k < 2560
  · exact chunkBlock19 k (by omega) h19
  by_cases h20 : k < 2688
  · exact chunkBlock20 k (by omega) h20
  by_cases h21 : k < 2816
  · exact chunkBlock21 k (by omega) h21
  by_cases h22 : k < 2944
  · exact chunkBlock22 k (by omega) h22
  by_cases h23 : k < 3072
  · exact chunkBlock23 k (by omega) h23
  by_cases h24 : k < 3200
  · exact chunkBlock24 k (by omega) h24
  by_cases h25 : k < 3328
  · exact chunkBlock25 k (by omega) h25
  by_cases h26 : k < 3456
  · exact chunkBlock26 k (by omega) h26
  by_cases h27 : k < 3584
  · exact chunkBlock27 k (by omega) h27
  by_cases h28 : k < 3712
  · exact chunkBlock28 k (by omega) h28
  by_cases h29 : k < 3840
  · exact chunkBlock29 k (by omega) h29
  by_cases h30 : k < 3968
  · exact chunkBlock30 k (by omega) h30
  by_cases h31 : k < 4096
  · exact chunkBlock31 k (by omega) h31
  by_cases h32 : k < 4224
  · exact chunkBlock32 k (by omega) h32
  by_cases h33 : k < 4352
  · exact chunkBlock33 k (by omega) h33
  by_cases h34 : k < 4480
  · exact chunkBlock34 k (by omega) h34
  by_cases h35 : k < 4608
  · exact chunkBlock35 k (by omega) h35
  by_cases h36 : k < 4736
  · exact chunkBlock36 k (by omega) h36
  by_cases h37 : k < 4864
  · exact chunkBlock37 k (by omega) h37
  by_cases h38 : k < 4992
  · exact chunkBlock38 k (by omega) h38
  by_cases h39 : k < 5120
  · exact chunkBlock39 k (by omega) h39
  by_cases h40 : k < 5248
  · exact chunkBlock40 k (by omega) h40
  exact chunkBlock41 k (by omega) (by omega)
#print axioms numericTableOk
end UlamGrowth
