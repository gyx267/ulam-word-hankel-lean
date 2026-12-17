import BalancedSixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk56 : ((List.range' 1792 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk57 : ((List.range' 1824 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk58 : ((List.range' 1856 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk59 : ((List.range' 1888 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSix
