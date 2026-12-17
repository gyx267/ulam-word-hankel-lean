import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk132 : ((List.range' 4224 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk133 : ((List.range' 4256 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk134 : ((List.range' 4288 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk135 : ((List.range' 4320 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
