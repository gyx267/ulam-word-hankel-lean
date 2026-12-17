import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk32 : ((List.range' 1024 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk33 : ((List.range' 1056 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk34 : ((List.range' 1088 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk35 : ((List.range' 1120 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
