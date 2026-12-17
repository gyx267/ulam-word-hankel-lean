import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk36 : ((List.range' 1152 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk37 : ((List.range' 1184 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk38 : ((List.range' 1216 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk39 : ((List.range' 1248 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
