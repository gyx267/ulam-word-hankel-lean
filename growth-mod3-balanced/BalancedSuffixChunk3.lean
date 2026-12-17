import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk12 : ((List.range' 384 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk13 : ((List.range' 416 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk14 : ((List.range' 448 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk15 : ((List.range' 480 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
