import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk168 : ((List.range' 5376 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk169 : ((List.range' 5408 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk170 : ((List.range' 5440 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk171 : ((List.range' 5472 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
