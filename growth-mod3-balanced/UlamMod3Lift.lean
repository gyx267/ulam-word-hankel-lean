import UlamWeightedSCCFast
open UlamWeightedSCC
namespace UlamGrowth.Mod3Lift

def phi (i : Nat) : Nat := (423499845160498033027406347251656918193158307608297884979927433409228229388917223529602554355421409062169597645770808764820240865001737296147175657364625772464417846969758286180616779304796885737253448877681349500389793163501264426546069585208513567747311614033937863860892243458524721296814752106449095001965262328750553038561738812136399337083919492585768905072190543298144845830 / 4^i) % 4

def bit (b : Bool) : Nat := if b then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checked : ∀ i : Fin 638, phi i.val < 3 ∧
    (row i.val).edges.all (fun (b,j) => j < 638 ∧
      phi j = (2*phi i.val + bit b)%3) = true := by
  decide +kernel

theorem potential (i j : Fin 638) (b : Bool) (h : (b,j.val) ∈ (row i.val).edges) :
    phi j.val = (2*phi i.val + bit b)%3 := by
  exact (of_decide_eq_true (List.all_eq_true.mp (checked i).2 _ h)).2

theorem edge_offset (i j : Fin 638) (b : Bool) (h : (b,j.val) ∈ (row i.val).edges)
    (d : Nat) :
    (2*((phi i.val+d)%3)+bit b)%3 = (phi j.val+2*d)%3 := by
  rw [potential i j b h]
  omega

def residueAfter (r : Nat) : List Bool → Nat
  | [] => r
  | b::bs => residueAfter ((2*r+bit b)%3) bs

inductive Path : Fin 638 → Fin 638 → List Bool → Prop where
  | nil (i) : Path i i []
  | cons {i j k : Fin 638} {b : Bool} {bs : List Bool}
      (edge : (b,j.val) ∈ (row i.val).edges) (tail : Path j k bs) : Path i k (b::bs)

theorem path_offset {i j : Fin 638} {bs : List Bool} (h : Path i j bs) (d : Nat) :
    residueAfter ((phi i.val+d)%3) bs =
      (phi j.val+(if bs.length%2=0 then d else 2*d))%3 := by
  induction h generalizing d with
  | nil => rfl
  | @cons i j k b bs e tail ih =>
    simp only [residueAfter, edge_offset i j b e, List.length_cons]
    rw [ih]
    split <;> split <;> omega

theorem seed_phi : phi 0 = 2 := by decide +kernel

theorem return_forced {bs : List Bool} (h : Path 0 0 bs) (d : Nat) :
    residueAfter ((2+d)%3) bs = (2+(if bs.length%2=0 then d else 2*d))%3 := by
  simpa only [seed_phi, Fin.val_zero] using path_offset h d

def baseBits : List Bool := "110110010110100110010110100110010".toList.map (· == '1')
def padA : List Bool := "110100110010".toList.map (· == '1')
def padB : List Bool := "11010010110100110010110100110010".toList.map (· == '1')
def endings : List (List Bool) :=
  ["", "1", "11010011000101", "11010011000"].map (fun s => s.toList.map (· == '1'))

theorem residue_append (v : Nat) (xs ys : List Bool) :
    residueAfter v (xs ++ ys) = residueAfter (residueAfter v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons b xs ih => exact ih _

def repeatPad (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ repeatPad w n

theorem repeat_keeps (w : List Bool) (hw : residueAfter 2 w = 2) (n : Nat) :
    residueAfter 2 (repeatPad w n) = 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatPad, residue_append, hw, ih]

theorem chosen_suffix_excludes_one {bs : List Bool} (h : Path 0 0 bs)
    (a b : Nat) (d : Fin 4) :
    residueAfter 0 (baseBits ++ bs ++ repeatPad padA a ++ repeatPad padB b ++ endings[d.val]!) ≠ 1 := by
  simp only [residue_append]
  rw [show residueAfter 0 baseBits = 2 by decide +kernel]
  rw [show residueAfter 2 bs = 2 by simpa using return_forced h 0]
  rw [repeat_keeps padA (by decide +kernel), repeat_keeps padB (by decide +kernel)]
  exact (show ∀ j : Fin 4, residueAfter 2 endings[j.val]! ≠ 1 by decide +kernel) d

#print axioms chosen_suffix_excludes_one
#print axioms checked
#print axioms return_forced
end UlamGrowth.Mod3Lift
