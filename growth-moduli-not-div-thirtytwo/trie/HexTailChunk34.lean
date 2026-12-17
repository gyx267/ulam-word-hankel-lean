import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk136 : ((List.range' 4352 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk137 : ((List.range' 4384 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk138 : ((List.range' 4416 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk139 : ((List.range' 4448 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
