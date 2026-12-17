import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk76 : ((List.range' 2432 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk77 : ((List.range' 2464 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk78 : ((List.range' 2496 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk79 : ((List.range' 2528 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
