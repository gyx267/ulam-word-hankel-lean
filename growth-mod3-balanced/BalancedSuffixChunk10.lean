import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk40 : ((List.range' 1280 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk41 : ((List.range' 1312 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk42 : ((List.range' 1344 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk43 : ((List.range' 1376 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
