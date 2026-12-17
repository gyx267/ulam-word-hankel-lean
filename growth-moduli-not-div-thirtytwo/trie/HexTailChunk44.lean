import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk176 : ((List.range' 5632 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk177 : ((List.range' 5664 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk178 : ((List.range' 5696 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk179 : ((List.range' 5728 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
