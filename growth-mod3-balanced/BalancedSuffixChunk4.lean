import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk16 : ((List.range' 512 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk17 : ((List.range' 544 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk18 : ((List.range' 576 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk19 : ((List.range' 608 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
