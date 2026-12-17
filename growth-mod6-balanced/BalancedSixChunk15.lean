import BalancedSixTableData
open UlamGrowth
namespace UlamGrowth.BalancedSix
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem chunk60 : ((List.range' 1920 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk61 : ((List.range' 1952 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk62 : ((List.range' 1984 32).all (checkTruth tab)) = true := by decide +kernel
theorem chunk63 : ((List.range' 2016 32).all (checkTruth tab)) = true := by decide +kernel
end UlamGrowth.BalancedSix
