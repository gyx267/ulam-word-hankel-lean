import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk72 : ((List.range' 2304 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk73 : ((List.range' 2336 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk74 : ((List.range' 2368 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk75 : ((List.range' 2400 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
