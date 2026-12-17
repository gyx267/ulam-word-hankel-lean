import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk104 : ((List.range' 3328 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk105 : ((List.range' 3360 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk106 : ((List.range' 3392 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk107 : ((List.range' 3424 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
