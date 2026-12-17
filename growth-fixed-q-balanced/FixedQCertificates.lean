import FixedQSwitch
import BalancedSixCore
namespace UlamGrowth.FixedQ
open UlamWeightedSCC UlamGrowthAssembly WeightedWalk
open BalancedSix (A B tailBits rawValue residue_is_numeric)
open Mod6Lift (repeatPad)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def lenFor (d : Nat) : Nat := ([16,17,22,23] : List Nat)[d]!

def s0 : State := decode 22327536009

theorem fastA : followWith BalancedSix.fast 13 s0 A = some s0 := by decide +kernel
theorem fastB : followWith BalancedSix.fast 13 s0 B = some s0 := by decide +kernel

def TailOK (d : Nat) (r : Fin 6) : Prop :=
    ((followWith BalancedSix.fast 13 s0 (tailBits d r.val)).map (fun s => s.flags[11]!)).getD false = true ∧
      (tailBits d r.val).length ≤ lenFor d ∧
      (tailBits d r.val).length % 4 = d ∧
      Mod6Lift.residueAfter 2 (tailBits d r.val) = r.val

private instance (d : Nat) (r : Fin 6) : Decidable (TailOK d r) := by unfold TailOK; infer_instance

private theorem tail0 : ∀ r, TailOK 0 r := by decide +kernel
private theorem tail1 : ∀ r, TailOK 1 r := by decide +kernel
private theorem tail2 : ∀ r, TailOK 2 r := by decide +kernel
private theorem tail3 : ∀ r, TailOK 3 r := by decide +kernel

theorem checkedTail (d : Fin 4) (r : Fin 6) : TailOK d.val r := by
  have hc : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
  rcases hc with h|h|h|h <;> rw [h]
  · exact tail0 r
  · exact tail1 r
  · exact tail2 r
  · exact tail3 r

end UlamGrowth.FixedQ
