import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk100 : ((List.range' 3200 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk101 : ((List.range' 3232 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk102 : ((List.range' 3264 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk103 : ((List.range' 3296 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
