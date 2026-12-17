import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk24 : ((List.range' 768 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk25 : ((List.range' 800 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk26 : ((List.range' 832 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk27 : ((List.range' 864 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
