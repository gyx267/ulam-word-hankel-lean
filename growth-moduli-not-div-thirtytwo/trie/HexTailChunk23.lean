import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk92 : ((List.range' 2944 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk93 : ((List.range' 2976 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk94 : ((List.range' 3008 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk95 : ((List.range' 3040 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
