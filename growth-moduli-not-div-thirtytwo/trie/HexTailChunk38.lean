import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk152 : ((List.range' 4864 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk153 : ((List.range' 4896 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk154 : ((List.range' 4928 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk155 : ((List.range' 4960 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
