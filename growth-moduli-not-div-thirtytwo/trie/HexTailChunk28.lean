import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk112 : ((List.range' 3584 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk113 : ((List.range' 3616 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk114 : ((List.range' 3648 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk115 : ((List.range' 3680 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
