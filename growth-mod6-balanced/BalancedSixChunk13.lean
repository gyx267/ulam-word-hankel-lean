import BalancedSixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk52 : ((List.range' 1664 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk53 : ((List.range' 1696 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk54 : ((List.range' 1728 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk55 : ((List.range' 1760 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSix
