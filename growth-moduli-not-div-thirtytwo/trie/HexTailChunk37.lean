import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk148 : ((List.range' 4736 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk149 : ((List.range' 4768 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk150 : ((List.range' 4800 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk151 : ((List.range' 4832 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
