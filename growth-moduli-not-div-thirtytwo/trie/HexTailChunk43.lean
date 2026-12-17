import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk172 : ((List.range' 5504 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk173 : ((List.range' 5536 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk174 : ((List.range' 5568 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk175 : ((List.range' 5600 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
