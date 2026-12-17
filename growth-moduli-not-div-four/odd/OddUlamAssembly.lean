import OddSwitchWords
import BalancedSixTableData
import UlamMod6Lift
import GluePacked
namespace UlamGrowth.Odd
open OddUlamCandidate
open UlamWeightedSCC UlamGrowthAssembly WeightedWalk
open BalancedSix (A B tailBits)
open Mod6Lift (repeatPad)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem graphPath {i j : Nat} {w : Word} (h : Reach adj i w j)
    (hi : i < size) (hj : j < size) :
    Mod3Lift.Path ⟨i,hi⟩ ⟨j,hj⟩ w := by
  induction h with
  | nil => exact .nil _
  | cons i k j b bs hm htail ih =>
    have hb := (adjBound hm).2
    exact .cons (by simpa [adj,hi] using hm) (ih hb hj)




def lenFor (d : Nat) : Nat := ([16,17,22,23] : List Nat)[d]!
def s0 : State := decode 22327536009

def TailOK (d : Nat) (r : Fin 6) : Prop :=
    ((follow 13 s0 (tailBits d r.val)).map (fun s => s.flags[11]!)).getD false = true ∧
      (tailBits d r.val).length ≤ lenFor d ∧
      (tailBits d r.val).length %4=d ∧ Mod6Lift.residueAfter 2 (tailBits d r.val) = r.val

structure ClosedFacts : Prop where
  ha : follow 13 s0 A = some s0
  hb : follow 13 s0 B = some s0
  tailOK : ∀ (d : Fin 4) (c : Fin 6), TailOK d.val c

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

private theorem filler (cert : ClosedFacts) (r : Nat) (hr : r ≤ 40) (c : Fin 6) :
    ∃ (d : Fin 4) (a b : Nat), 116 = r+12*a+32*b+(tailBits d.val c.val).length := by
  let d : Fin 4 := ⟨(116-r)%4,by omega⟩
  let e := (tailBits d.val c.val).length
  have he : e ≤ lenFor d.val ∧ e%4=d.val := ⟨(cert.tailOK d c).2.1,(cert.tailOK d c).2.2.1⟩
  have hval : d.val=(116-r)%4 := rfl
  have hcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  have habq : 14 ≤ (116-r-e)/4 := by
    rcases hcases with h|h|h|h <;> simp [lenFor,h] at he <;> omega
  obtain ⟨a,b,hab⟩ := padSemigroup ((116-r-e)/4) habq
  exact ⟨d,a,b,by omega⟩

def offset (q h : Nat) := 155+(q-1)*(h*140)
def oddResidue (q : Nat) (w : Word) := rawValue 0 w %q

private theorem raw_eq (v : Nat) (w : Word) : rawValue v w = applyBits v w := by
  induction w generalizing v with
  | nil => simp [rawValue,applyBits,value]
  | cons b w ih =>
    rw [rawValue,ih]
    have hb : bit b = Mod3Lift.bit b := by cases b <;> rfl
    simp only [applyBits,value,List.length_cons,Nat.pow_succ,Nat.add_mul,hb]
    ac_rfl

private theorem loopApp {a b : Word} (ha : follow 13 s0 a = some s0)
    (hb : follow 13 s0 b = some s0) : follow 13 s0 (a++b) = some s0 := by
  simpa [follow_append,ha] using hb

private theorem loopRep {w : Word} (h : follow 13 s0 w = some s0) (n : Nat) :
    follow 13 s0 (rep w n) = some s0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact loopApp h ih

private theorem loopSuper {p w : Word} (hp : follow 13 s0 p = some s0)
    (hw : follow 13 s0 w = some s0) (h : Nat) :
    follow 13 s0 (super h p w) = some s0 :=
  loopApp (loopRep hp _) hw

private theorem loopGroup {p w : Word} (hp : follow 13 s0 p = some s0)
    (hw : follow 13 s0 w = some s0) (h s k : Nat) :
    follow 13 s0 (group h s k p w) = some s0 :=
  loopApp (loopRep (loopSuper hp hw h) _) (loopRep (loopSuper hp hp h) _)

private theorem loopSwitch (ha : follow 13 s0 A = some s0)
    (hb : follow 13 s0 B = some s0) (q h i j : Nat) :
    follow 13 s0 (switches q h i j) = some s0 := by
  have ha' : follow 13 s0 (readBits OddUlamCandidate.a) = some s0 := by
    rw [show readBits OddUlamCandidate.a = A by decide +kernel]; exact ha
  have hb' : follow 13 s0 (readBits OddUlamCandidate.b) = some s0 := by
    rw [show readBits OddUlamCandidate.b = B by decide +kernel]; exact hb
  exact loopApp (loopGroup (loopRep hb' 3) (loopRep ha' 8) _ _ _)
    (loopGroup (loopApp hb' ha') (loopApp ha' hb') _ _ _)

private theorem followReplay {w : Word} (hw : follow 13 s0 w = some s0) (n : Nat) :
    follow 13 s0 (repeatPad w n) = some s0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact loopApp hw ih

private theorem oddAccepted (cert : ClosedFacts) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q h t : Nat) (hq : 0<q) (ho : q%2=1) (hh : 0<h)
    (horder : ME q (2^h) 1) (r : Word × Nat) (color : Fin q)
    (hr : r ∈ labeledWalks adj t root) :
    ∃ pad : Word, (base ++ (r.1 ++ pad)).length = t+149+(q-1)*(h*140) ∧
      ulam (base ++ (r.1 ++ pad)) = true ∧ oddResidue q (base ++ (r.1 ++ pad)) = color.val := by
  have hroot : root < size := by decide
  obtain ⟨hlen,hreach⟩ := labeled_mem adj t root r hr
  have hs := reach_bound hreach hroot
  obtain ⟨u,hu,hret⟩ := returnWitness r.2 hs
  have hu40 : u.length ≤ 40 := Nat.le_trans hu (okParts r.2 hs).1.2
  let c : Fin 6 := ⟨color.val % 3,by omega⟩
  obtain ⟨d,a,b,hab⟩ := filler cert u.length hu40 c
  let p := ((base ++ (r.1 ++ u)) ++ (repeatPad A a ++ repeatPad B b))
  let x := rawValue 0 p
  let tail := tailBits d.val c.val
  have hx : ME 3 x 2 := by
    have hpath : Mod3Lift.Path 0 0 (r.1 ++ u) := graphPath (reach_append hreach hret) hroot hroot
    have hr0 := Mod6Lift.root_return hpath
    have hm : x % 6 = 2 := by
      dsimp [x]
      rw [←residue_is_numeric 0]
      change Mod6Lift.residueAfter 0 p = 2
      simp only [p,Mod6Lift.residue_append]
      rw [show Mod6Lift.residueAfter 0 base = 2 by decide +kernel, ←Mod6Lift.residue_append 2, hr0]
      rw [Mod6Lift.repeat_keeps A (by decide +kernel), Mod6Lift.repeat_keeps B (by decide +kernel)]
    unfold ME
    rw [←Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6), hm]
  have htail : ME 3 (applyBits 2 tail) color.val := by
    have H := (cert.tailOK d c).2.2.2
    change Mod6Lift.residueAfter 2 tail = c.val at H
    unfold ME
    rw [←raw_eq,←Nat.mod_mod_of_dvd (rawValue 2 tail) (by decide : 3∣6)]
    rw [←residue_is_numeric 2,H]
    exact Nat.mod_mod _ _
  obtain ⟨i,hi,j,hj,hval⟩ := reachThroughTail hq ho hh horder tail (fun _ => ⟨hx,htail⟩)
  let wire := switches q h i j ++ tail
  have wlen : wire.length = (q-1)*(h*140) + tail.length := by
    simp only [wire,List.length_append,switchLen hq hh hi hj]
  let p' := repeatPad A a ++ (repeatPad B b ++ wire)
  have hseed := seed_real hf
  have ha := cert.ha
  have hb := cert.hb
  have ht := (cert.tailOK d c).1
  change ((follow 13 s0 tail).map (fun s => s.flags[11]!)).getD false = true at ht
  cases hz : follow 13 s0 tail with
  | none => simp [hz] at ht
  | some z =>
    have hacc : z.flags[11]! = true := by simpa [hz] using ht
    have hp' : follow 13 s0 p' = some z := by
      simp only [p',wire,follow_append,followReplay ha,followReplay hb,loopSwitch ha hb,hz,Option.some_bind]
    have hsr : state 13 base = decode (row root).bits := by rw [hseed]; rfl
    have hrun : follow 13 (state 13 base) ((r.1 ++ u) ++ p') = some z := by
      rw [follow_append,hsr,follows he (reach_append hreach hret)]
      exact hp'
    have hs13 : Safe 13 base := safe_cutoff_mono (by decide : 11 ≤ 13) (old_safe hf)
    obtain ⟨_,hstate⟩ := follow_sound (by decide : 3 ≤ 13) (by decide : 2*13-2 ≤ base.length) hs13 hrun
    have hb33 : base.length = 33 := by decide
    have hw : (base ++ (r.1 ++ (u ++ p'))).length = t+149+(q-1)*(h*140) := by
      simp only [p',List.length_append,hb33,hlen,wlen]
      have rlen : ∀ w k, (repeatPad w k).length = k*w.length := by
        intro w k
        induction k with
        | zero => simp [repeatPad]
        | succ k ih => simp [repeatPad,ih,Nat.succ_mul,Nat.add_comm]
      rw [rlen,rlen,show A.length = 12 by decide, show B.length = 32 by decide]
      change 116 = u.length + 12*a + 32*b + tail.length at hab
      omega
    refine ⟨u ++ p',hw,?_,?_⟩
    · have hl : 2*13-2 ≤ (base ++ (r.1 ++ (u ++ p'))).length := by omega
      rw [←state_accepts (by decide : 2 ≤ 13) hl]
      rw [show state 13 (base ++ (r.1 ++ (u ++ p'))) = z by simpa only [List.append_assoc] using hstate]
      exact hacc
    · have hword : base ++ (r.1 ++ (u ++ p')) = p ++ wire := by simp [p,p',List.append_assoc]
      rw [hword]
      unfold oddResidue
      rw [raw_eq,applyAppend,←raw_eq 0 p]
      have hcolor := Nat.mod_eq_of_lt color.isLt
      unfold ME at hval
      exact hval.trans hcolor
def oddCountResidue (q n r : Nat) : Nat :=
  ((words n).filter (fun w => ulam w && decide (oddResidue q w = r))).length

theorem balanced_of_odd_order (cert : ClosedFacts) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q h n : Nat) (hq : 0<q) (ho : q%2=1) (hh : 0<h) (horder : ME q (2^h) 1) (hn : offset q h ≤ n) :
    ∃ (N : Nat) (family : Fin q → List Word),
      1142^(n-offset q h) ≤ 1000^(n-offset q h) * N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ oddResidue q w = color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin q, N ≤ oddCountResidue q n i.val) := by
  classical
  let t := n-offset q h
  let rs := labeledWalks adj (t+6) root
  let pad (color : Fin q) (r : Word × Nat) : Word :=
    if hr : r ∈ rs then Classical.choose (oddAccepted cert hf he q h (t+6) hq ho hh horder r color hr) else []
  let family (color : Fin q) := rs.map (fun r => base ++ (r.1 ++ pad color r))
  have hFamily : ∀ color, (family color).Nodup ∧ (family color).length = rs.length ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ oddResidue q w = color.val := by
    intro color
    refine ⟨?_,List.length_map _,?_⟩
    · have hh := labeled_padded_nodup adj labels (pad color) (t+6) root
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
      have H := Classical.choose_spec (oddAccepted cert hf he q h (t+6) hq ho hh horder r color hr)
      exact ⟨H.1.trans (by dsimp [t,offset] at *; omega),H.2⟩
  refine ⟨rs.length,family,?_,hFamily,?_,?_⟩
  · have hm := labeled_mass adj wt 1142 1000 100000000 wtStep wtBound (t+6) root
    rw [show wt root = 49872505 by decide] at hm
    exact UlamPadding.remove_weight _ _ hm
  · intro i j h w hw hi
    exact h (Fin.ext (((hFamily i).2.2 w hw).2.2.symm.trans ((hFamily j).2.2 w hi).2.2))
  · intro i
    rw [← (hFamily i).2.1]
    unfold oddCountResidue
    apply subset_length_of_nodup (hFamily i).1
    intro w hw
    obtain ⟨hl,hu,hr⟩ := (hFamily i).2.2 w hw
    apply List.mem_filter.mpr
    exact ⟨(words_mem n w).mpr hl,by simp [hu,hr]⟩


#print axioms balanced_of_odd_order
end UlamGrowth.Odd
