import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk128 : ((List.range' 4096 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk129 : ((List.range' 4128 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk130 : ((List.range' 4160 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk131 : ((List.range' 4192 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
