import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk4 : ((List.range' 128 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk5 : ((List.range' 160 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk6 : ((List.range' 192 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk7 : ((List.range' 224 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
