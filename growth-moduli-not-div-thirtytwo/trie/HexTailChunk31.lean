import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk124 : ((List.range' 3968 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk125 : ((List.range' 4000 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk126 : ((List.range' 4032 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk127 : ((List.range' 4064 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
