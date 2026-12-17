import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk160 : ((List.range' 5120 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk161 : ((List.range' 5152 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk162 : ((List.range' 5184 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk163 : ((List.range' 5216 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
