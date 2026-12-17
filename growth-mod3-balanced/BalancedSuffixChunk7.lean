import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk28 : ((List.range' 896 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk29 : ((List.range' 928 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk30 : ((List.range' 960 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk31 : ((List.range' 992 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
