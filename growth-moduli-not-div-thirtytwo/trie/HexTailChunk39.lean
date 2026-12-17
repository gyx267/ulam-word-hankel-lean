import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk156 : ((List.range' 4992 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk157 : ((List.range' 5024 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk158 : ((List.range' 5056 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk159 : ((List.range' 5088 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
