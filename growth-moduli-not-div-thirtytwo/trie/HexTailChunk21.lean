import HexTailTableData
open UlamGrowth
namespace UlamGrowth.HexTail
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk84 : ((List.range' 2688 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk85 : ((List.range' 2720 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk86 : ((List.range' 2752 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk87 : ((List.range' 2784 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.HexTail
