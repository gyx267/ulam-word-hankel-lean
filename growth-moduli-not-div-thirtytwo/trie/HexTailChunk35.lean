import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk140 : ((List.range' 4480 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk141 : ((List.range' 4512 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk142 : ((List.range' 4544 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk143 : ((List.range' 4576 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
