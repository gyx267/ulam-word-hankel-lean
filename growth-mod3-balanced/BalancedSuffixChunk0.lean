import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk0 : ((List.range' 0 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk1 : ((List.range' 32 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk2 : ((List.range' 64 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk3 : ((List.range' 96 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
