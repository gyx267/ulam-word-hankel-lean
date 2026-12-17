import BalancedSixTableData
import UlamMod6Lift
namespace UlamGrowth.FixedQ
open BalancedSix (A B tailBits)
open Mod6Lift (repeatPad)
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def digit (b : Bool) : Nat := if b then 1 else 0
def eval (q v : Nat) (w : List Bool) : Nat :=
  w.foldl (fun x b => (2*x+digit b)%q) v
def X := repeatPad A 8
def Y := repeatPad B 3
def suffix (d color : Nat) := tailBits d color
def switch (total k : Nat) := repeatPad X k ++ repeatPad Y (total-k)
theorem lengths : X.length = 96 ∧ Y.length = 96 := by decide +kernel
theorem q5 (d : Fin 4) (x r : Fin 5) :
    ((List.range 5).any (fun k => eval 5 x.val (switch 4 k ++ suffix d.val 0) == r.val)) = true := by
  revert d x r
  decide +kernel
theorem q7 (d : Fin 4) (x r : Fin 7) :
    ((List.range 7).any (fun k => eval 7 x.val (switch 6 k ++ suffix d.val 0) == r.val)) = true := by
  revert d x r
  decide +kernel
theorem q9 (d : Fin 4) (x r : Fin 9) (hx : x.val % 3 = 2) :
    ((List.range 3).any (fun k => eval 9 x.val (switch 2 k ++ suffix d.val (r.val % 3)) == r.val)) = true := by
  revert d x r hx
  decide +kernel
#print axioms lengths
#print axioms q5
#print axioms q7
#print axioms q9
end UlamGrowth.FixedQ
