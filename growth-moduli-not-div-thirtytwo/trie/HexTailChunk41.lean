import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk164 : ((List.range' 5248 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk165 : ((List.range' 5280 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk166 : ((List.range' 5312 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk167 : ((List.range' 5344 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
