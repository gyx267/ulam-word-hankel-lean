import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk120 : ((List.range' 3840 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk121 : ((List.range' 3872 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk122 : ((List.range' 3904 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk123 : ((List.range' 3936 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
