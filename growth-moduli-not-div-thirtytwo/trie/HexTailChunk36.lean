import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk144 : ((List.range' 4608 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk145 : ((List.range' 4640 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk146 : ((List.range' 4672 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk147 : ((List.range' 4704 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
