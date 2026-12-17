import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk96 : ((List.range' 3072 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk97 : ((List.range' 3104 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk98 : ((List.range' 3136 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk99 : ((List.range' 3168 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
