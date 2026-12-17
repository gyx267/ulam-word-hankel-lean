import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk108 : ((List.range' 3456 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk109 : ((List.range' 3488 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk110 : ((List.range' 3520 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk111 : ((List.range' 3552 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
