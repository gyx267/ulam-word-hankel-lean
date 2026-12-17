import BalancedSuffixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSuffix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk48 : ((List.range' 1536 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk49 : ((List.range' 1568 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk50 : ((List.range' 1600 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk51 : ((List.range' 1632 23).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSuffix
