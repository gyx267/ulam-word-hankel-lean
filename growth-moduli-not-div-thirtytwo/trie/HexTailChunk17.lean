import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk68 : ((List.range' 2176 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk69 : ((List.range' 2208 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk70 : ((List.range' 2240 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk71 : ((List.range' 2272 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
