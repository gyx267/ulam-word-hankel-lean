import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk116 : ((List.range' 3712 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk117 : ((List.range' 3744 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk118 : ((List.range' 3776 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk119 : ((List.range' 3808 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
