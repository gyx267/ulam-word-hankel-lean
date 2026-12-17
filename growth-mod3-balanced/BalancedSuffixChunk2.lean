import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk8 : ((List.range' 256 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk9 : ((List.range' 288 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk10 : ((List.range' 320 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk11 : ((List.range' 352 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
