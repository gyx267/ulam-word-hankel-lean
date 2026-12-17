import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk80 : ((List.range' 2560 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk81 : ((List.range' 2592 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk82 : ((List.range' 2624 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk83 : ((List.range' 2656 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
