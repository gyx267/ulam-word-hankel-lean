import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk44 : ((List.range' 1408 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk45 : ((List.range' 1440 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk46 : ((List.range' 1472 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk47 : ((List.range' 1504 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
