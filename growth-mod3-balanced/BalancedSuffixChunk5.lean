import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk20 : ((List.range' 640 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk21 : ((List.range' 672 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk22 : ((List.range' 704 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk23 : ((List.range' 736 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
