import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk64 : ((List.range' 2048 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk65 : ((List.range' 2080 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk66 : ((List.range' 2112 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk67 : ((List.range' 2144 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
