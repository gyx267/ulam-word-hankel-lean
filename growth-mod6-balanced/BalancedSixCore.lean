import BalancedSixTableData
import UlamMod6Lift
import GluePacked
namespace UlamGrowth.BalancedSix
open UlamWeightedSCC UlamGrowthAssembly WeightedWalk
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def lenFor (d : Nat) : Nat := ([16,17,22,23] : List Nat)[d]!

def s0 : State := decode 22327536009

private theorem fastA : followWith fast 13 s0 A = some s0 := by decide +kernel
private theorem fastB : followWith fast 13 s0 B = some s0 := by decide +kernel

private def TailOK (d : Nat) (r : Fin 6) : Prop :=
    ((followWith fast 13 s0 (tailBits d r.val)).map (fun s => s.flags[11]!)).getD false = true ∧
      (tailBits d r.val).length ≤ lenFor d ∧
      (tailBits d r.val).length % 4 = d ∧
      Mod6Lift.residueAfter 2 (tailBits d r.val) = r.val

private instance (d : Nat) (r : Fin 6) : Decidable (TailOK d r) := by unfold TailOK; infer_instance

private theorem tail0 : ∀ r, TailOK 0 r := by decide +kernel
private theorem tail1 : ∀ r, TailOK 1 r := by decide +kernel
private theorem tail2 : ∀ r, TailOK 2 r := by decide +kernel
private theorem tail3 : ∀ r, TailOK 3 r := by decide +kernel

private theorem checkedTail (d : Fin 4) (r : Fin 6) : TailOK d.val r := by
  have hc : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
  rcases hc with h|h|h|h <;> rw [h]
  · exact tail0 r
  · exact tail1 r
  · exact tail2 r
  · exact tail3 r

private theorem padAccepted (hf2 : fast = ulam) (hf : UlamGrowth.fast = ulam) (a b : Nat) (d : Fin 4) (r : Fin 6) :
    ∃ s', follow 13 (state 13 base)
      ((List.replicate a A).flatten ++ (List.replicate b B).flatten ++ tailBits d.val r.val)
        = some s' ∧ s'.flags[11]! = true := by
  have seed : state 13 base = s0 := seed_real hf
  have ha := fastA
  have hb := fastB
  rw [hf2,followWith_original,← seed] at ha hb
  have ht := (checkedTail d r).1
  rw [hf2,followWith_original,←seed] at ht
  cases hx : follow 13 (state 13 base) (tailBits d.val r.val) with
  | none => simp [hx] at ht
  | some s => exact ⟨s,paddingBlocks base A B _ 13 ha hb hx a b,by simpa [hx] using ht⟩

private theorem newPadding (n r : Nat) (hn : 149 ≤ n) (hr : r ≤ 40) (color : Fin 6) :
    ∃ (d : Fin 4) (a b : Nat), n = 33+(n-149)+r+12*a+32*b+(tailBits d.val color.val).length := by
  let d : Fin 4 := ⟨(116-r)%4,by omega⟩
  let e := (tailBits d.val color.val).length
  have he : e ≤ lenFor d.val ∧ e%4=d.val := ⟨(checkedTail d color).2.1,(checkedTail d color).2.2.1⟩
  have hval : d.val=(116-r)%4 := rfl
  have hcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  have habq : 14 ≤ (116-r-e)/4 := by
    rcases hcases with h|h|h|h <;>
      simp [lenFor,h] at he <;> omega
  obtain ⟨a,b,hab⟩ := padSemigroup ((116-r-e)/4) habq
  refine ⟨d,a,b,?_⟩
  change n = 33+(n-149)+r+12*a+32*b+e
  omega

private theorem graphPath {i j : Nat} {w : Word} (h : Reach adj i w j)
    (hi : i < size) (hj : j < size) :
    Mod3Lift.Path ⟨i,hi⟩ ⟨j,hj⟩ w := by
  induction h with
  | nil => exact .nil _
  | cons i k j b bs hm htail ih =>
    have hb := (adjBound hm).2
    exact .cons (by simpa [adj,hi] using hm) (ih hb hj)

def rawValue (v : Nat) : Word → Nat
  | [] => v
  | b::bs => rawValue (2*v+Mod3Lift.bit b) bs

theorem residue_is_numeric (v : Nat) (w : Word) :
    Mod6Lift.residueAfter (v%6) w = rawValue v w % 6 := by
  induction w generalizing v with
  | nil => rfl
  | cons b bs ih =>
    simp only [Mod6Lift.residueAfter,rawValue]
    rw [show (2*(v%6)+Mod3Lift.bit b)%6 = (2*v+Mod3Lift.bit b)%6 by omega]
    exact ih _

def residue (w : Word) : Nat := rawValue 0 w % 6

private theorem acceptedColor (hf2 : fast = ulam) (hf : UlamGrowth.fast = ulam) (he : EdgeSound)
    (n : Nat) (hn : 149 ≤ n) (r : Word × Nat) (color : Fin 6)
    (hr : r ∈ labeledWalks adj (n-149) root) :
    ∃ pad : Word, (base ++ (r.1 ++ pad)).length = n ∧
      ulam (base ++ (r.1 ++ pad)) = true ∧ residue (base ++ (r.1 ++ pad)) = color.val := by
  have hroot : root < size := by decide
  obtain ⟨hlen,hreach⟩ := labeled_mem adj (n-149) root r hr
  have hs := reach_bound hreach hroot
  obtain ⟨u,hu,hret⟩ := returnWitness r.2 hs
  have hu40 : u.length ≤ 40 := Nat.le_trans hu (okParts r.2 hs).1.2
  obtain ⟨d,a,b,hnEq⟩ := newPadding n u.length hn hu40 color
  obtain ⟨z,hpad,hacc⟩ := padAccepted hf2 hf a b d color
  have hseed : state 13 base = decode (row root).bits := by
    rw [seed_real hf]
    rfl
  have hreturn := follows he (reach_append hreach hret)
  have hrun : follow 13 (state 13 base)
      ((r.1 ++ u) ++ ((List.replicate a A).flatten ++ (List.replicate b B).flatten ++ tailBits d.val color.val))
        = some z := by
    rw [follow_append,hseed,hreturn,← hseed]
    exact hpad
  have hs13 : Safe 13 base := safe_cutoff_mono (by decide : 11 ≤ 13) (old_safe hf)
  obtain ⟨_,hstate⟩ := follow_sound (by decide : 3 ≤ 13) (by decide : 2*13-2 ≤ base.length) hs13 hrun
  let p : Word := (List.replicate a A).flatten ++ (List.replicate b B).flatten ++ tailBits d.val color.val
  have hb : base.length = 33 := by decide
  have hw : (base ++ (r.1 ++ (u ++ p))).length = n := by
    simp only [p,List.length_append,hb,hlen,flatten_replicate_length]
    rw [show A.length = 12 by decide, show B.length = 32 by decide]
    omega
  refine ⟨u ++ p,hw,?_,?_⟩
  · have hl : 2*13-2 ≤ (base ++ (r.1 ++ (u ++ p))).length := by omega
    rw [←state_accepts (by decide : 2 ≤ 13) hl]
    have hstate' : state 13 (base ++ (r.1 ++ (u ++ p))) = z := by
      simpa only [List.append_assoc,p] using hstate
    rw [hstate']
    exact hacc
  · have hpath : Mod3Lift.Path 0 0 (r.1 ++ u) := graphPath (reach_append hreach hret) hroot hroot
    have hr0 : Mod6Lift.residueAfter 2 (r.1 ++ u) = 2 := Mod6Lift.root_return hpath
    have rep : ∀ w q, (List.replicate q w).flatten = Mod6Lift.repeatPad w q := by
      intro w q
      induction q with
      | zero => rfl
      | succ q ih => simp [List.replicate_succ,Mod6Lift.repeatPad,ih]
    unfold residue
    rw [← residue_is_numeric 0]
    change Mod6Lift.residueAfter 0 (base ++ (r.1 ++ (u ++ p))) = _
    rw [← List.append_assoc r.1 u p, Mod6Lift.residue_append 0 base ((r.1 ++ u) ++ p)]
    rw [show Mod6Lift.residueAfter 0 base = 2 by decide +kernel]
    rw [Mod6Lift.residue_append 2 (r.1 ++ u) p, hr0]
    simp only [p,Mod6Lift.residue_append,rep]
    rw [Mod6Lift.repeat_keeps A (by decide +kernel), Mod6Lift.repeat_keeps B (by decide +kernel)]
    exact (checkedTail d color).2.2.2

theorem balanced_under_certificates (hf2 : fast = ulam) (hf : UlamGrowth.fast = ulam) (he : EdgeSound)
    (hlabels : ∀ i, (adj i).Pairwise (fun a b => a.1 ≠ b.1)) (t : Nat) :
    ∃ (N : Nat) (family : Fin 6 → List Word),
      1142^t ≤ 1000^t * N ∧
      ∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = t+155 ∧ ulam w = true ∧ residue w = color.val := by
  classical
  let n := t+155
  let rs := labeledWalks adj (n-149) root
  let pad (color : Fin 6) (r : Word × Nat) : Word :=
    if hr : r ∈ rs then Classical.choose (acceptedColor hf2 hf he n (by dsimp [n]; omega) r color hr)
    else []
  let family (color : Fin 6) := rs.map (fun r => base ++ (r.1 ++ pad color r))
  refine ⟨rs.length,family,?_,?_⟩
  · have hm := labeled_mass adj wt 1142 1000 100000000 wtStep wtBound (n-149) root
    rw [show wt root = 49872505 by decide] at hm
    rw [show n-149=t+6 by dsimp [n]; omega] at hm
    exact UlamPadding.remove_weight _ _ hm
  · intro color
    refine ⟨?_,List.length_map _,?_⟩
    · have hh := labeled_padded_nodup adj hlabels (pad color) (n-149) root
      change (rs.map (fun r => base ++ (r.1 ++ pad color r))).Nodup
      have hmap : rs.map (fun r => base ++ (r.1 ++ pad color r)) =
          (rs.map (fun r => r.1 ++ pad color r)).map (fun w => base ++ w) := by simp [List.map_map]
      rw [hmap,List.Nodup,List.pairwise_map]
      apply hh.imp
      intro a b hne heq
      exact hne (List.append_cancel_left heq)
    · intro w hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      dsimp only [pad]
      rw [dif_pos hr]
      exact Classical.choose_spec (acceptedColor hf2 hf he n (by dsimp [n]; omega) r color hr)

#print axioms balanced_under_certificates
end UlamGrowth.BalancedSix
