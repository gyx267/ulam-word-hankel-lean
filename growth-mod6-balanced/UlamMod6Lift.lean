import UlamMod3Lift
open UlamWeightedSCC
namespace UlamGrowth.Mod6Lift
open Mod3Lift (bit)

def psi (i : Nat) : Nat :=
  Mod3Lift.phi i + if Mod3Lift.phi i % 2 = ((row i).bits / 4096) % 2 then 0 else 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checked : ∀ i : Fin 638, psi i.val < 6 ∧
    (row i.val).edges.all (fun (b,j) => j < 638 ∧
      psi j = (2*psi i.val + bit b)%6) = true := by
  decide +kernel

theorem potential (i j : Fin 638) (b : Bool) (h : (b,j.val) ∈ (row i.val).edges) :
    psi j.val = (2*psi i.val + bit b)%6 := by
  exact (of_decide_eq_true (List.all_eq_true.mp (checked i).2 _ h)).2

def residueAfter (r : Nat) : List Bool → Nat
  | [] => r
  | b::bs => residueAfter ((2*r+bit b)%6) bs

theorem residue_append (v : Nat) (xs ys : List Bool) :
    residueAfter v (xs ++ ys) = residueAfter (residueAfter v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons b xs ih => exact ih _

theorem path_invariant {i j : Fin 638} {bs : List Bool} (h : Mod3Lift.Path i j bs) :
    residueAfter (psi i.val) bs = psi j.val := by
  induction h with
  | nil => rfl
  | @cons i j k b bs e tail ih =>
    simp only [residueAfter, ←potential i j b e]
    exact ih

theorem root_psi : psi 0 = 2 := by decide +kernel

theorem root_return {bs : List Bool} (h : Mod3Lift.Path 0 0 bs) :
    residueAfter 2 bs = 2 := by
  simpa only [root_psi,Fin.val_zero] using path_invariant h

def repeatPad (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ repeatPad w n

theorem repeat_keeps (w : List Bool) (hw : residueAfter 2 w = 2) (n : Nat) :
    residueAfter 2 (repeatPad w n) = 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatPad,residue_append,hw,ih]

#print axioms checked
#print axioms root_return
end UlamGrowth.Mod6Lift
