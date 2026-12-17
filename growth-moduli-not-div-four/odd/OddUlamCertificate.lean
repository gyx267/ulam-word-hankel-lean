import OddUlamAssembly
namespace UlamGrowth.Odd
open UlamGrowthAssembly
open BalancedSix (A B tailBits fast)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def FastTailOK (d : Nat) (r : Fin 6) : Prop :=
    ((followWith BalancedSix.fast 13 s0 (tailBits d r.val)).map (fun s => s.flags[11]!)).getD false = true ∧
      (tailBits d r.val).length ≤ lenFor d ∧
      (tailBits d r.val).length %4=d ∧ Mod6Lift.residueAfter 2 (tailBits d r.val) = r.val

private instance (d : Nat) (r : Fin 6) : Decidable (FastTailOK d r) := by unfold FastTailOK; infer_instance
private theorem fastA : followWith BalancedSix.fast 13 s0 A = some s0 := by decide +kernel
private theorem fastB : followWith BalancedSix.fast 13 s0 B = some s0 := by decide +kernel
private theorem tail0 : ∀ r, FastTailOK 0 r := by decide +kernel
private theorem tail1 : ∀ r, FastTailOK 1 r := by decide +kernel
private theorem tail2 : ∀ r, FastTailOK 2 r := by decide +kernel
private theorem tail3 : ∀ r, FastTailOK 3 r := by decide +kernel

private theorem checked (d : Fin 4) (r : Fin 6) : FastTailOK d.val r := by
  have hc : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  rcases hc with h|h|h|h <;> rw [h]
  · exact tail0 r
  · exact tail1 r
  · exact tail2 r
  · exact tail3 r

theorem closedFacts (hf : BalancedSix.fast = ulam) : ClosedFacts := by
  have hA := fastA
  have hB := fastB
  rw [hf,followWith_original] at hA hB
  refine ⟨hA,hB,?_⟩
  intro d r
  have H := checked d r
  unfold FastTailOK at H
  rwa [hf,followWith_original] at H

#print axioms closedFacts
end UlamGrowth.Odd
