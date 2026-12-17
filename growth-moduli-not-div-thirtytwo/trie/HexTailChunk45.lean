import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk180 : ((List.range' 5760 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk181 : ((List.range' 5792 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk182 : ((List.range' 5824 12).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
