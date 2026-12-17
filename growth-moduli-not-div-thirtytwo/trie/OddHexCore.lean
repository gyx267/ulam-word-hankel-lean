import OddHexChoose
namespace UlamGrowth.OddHex
open Odd (ClosedFacts s0 rawValue residue_is_numeric oddResidue oddCountResidue)

def offset (q h : Nat) := 187+(q-1)*(h*140)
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




def TailOK (tail : Word) (d c : Nat) : Prop :=
    ((follow 13 s0 tail).map (fun s => s.flags[11]!)).getD false = true ∧
      tail.length ≤ 51 ∧ tail.length%4=d ∧ 4 ≤ tail.length ∧ rawValue 2 tail%48=c

def TailFacts (tailBits48 : Nat → Nat → Word) : Prop :=
    ∀ (d : Fin 4) (c : Fin 48), covered c.val=true → TailOK (tailBits48 d.val c.val) d.val c.val

private theorem filler {tailBits48 : Nat → Nat → Word} (cert : TailFacts tailBits48)
    (r : Nat) (hr : r ≤ 40) (c : Fin 48) (hc : covered c.val=true) :
    ∃ (d : Fin 4) (a b : Nat), 148 = r+12*a+32*b+(tailBits48 d.val c.val).length := by
  let d : Fin 4 := ⟨(148-r)%4,by omega⟩
  let e := (tailBits48 d.val c.val).length
  have ht := cert d c hc
  have he : e ≤ 51 ∧ e%4=d.val := ⟨ht.2.1,ht.2.2.1⟩
  have hval : d.val=(148-r)%4 := rfl
  have habq : 14 ≤ (148-r-e)/4 := by omega
  obtain ⟨a,b,hab⟩ := padSemigroup ((148-r-e)/4) habq
  exact ⟨d,a,b,by omega⟩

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


private theorem crt16 {q x y : Nat} (hq : 0<q) (ho : q%2=1)
    (hc : ME q x y) (hp : ME 16 x y) : ME (16*q) x y := by
  let a := x%(16*q)
  let b := y%(16*q)
  have ha : a < 16*q := Nat.mod_lt _ (by omega)
  have hb : b < 16*q := Nat.mod_lt _ (by omega)
  have hc' : ME q a b := by
    unfold ME
    simp only [a,b,Nat.mod_mod_of_dvd _ (show q ∣ 16*q from ⟨16, by omega⟩)]
    exact hc
  have hp' : a%16=b%16 := by
    simp only [a,b,Nat.mod_mod_of_dvd _ (show 16 ∣ 16*q from ⟨q,rfl⟩)]
    exact hp
  have haR : a = (a/16)*2^4+a%16 := by omega
  have hbR : b = (b/16)*2^4+a%16 := by omega
  rw [haR,hbR] at hc'
  have hdiv := cancelPow (k := 4) ho (cancelAdd hq hc')
  have hdiv' : a/16=b/16 := by
    unfold ME at hdiv
    rw [Nat.mod_eq_of_lt (by omega : a/16<q),Nat.mod_eq_of_lt (by omega : b/16<q)] at hdiv
    exact hdiv
  change a=b
  omega

private theorem sameShortMod (x y : Nat) (tail : Word) (h : 4≤tail.length) :
    ME 16 (applyBits x tail) (applyBits y tail) := by
  have hp : 16 ∣ 2^tail.length := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    exact ⟨2^k,by rw [hk,Nat.pow_add]⟩
  have hz := Nat.mod_eq_zero_of_dvd hp
  simp [ME,applyBits,Nat.add_mod,Nat.mul_mod,hz]

private theorem hexAccepted (cert : ClosedFacts) {tailBits48 : Nat → Nat → Word}
    (tails : TailFacts tailBits48) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q h t : Nat) (hq : 0<q) (ho : q%2=1) (hh : 0<h)
    (horder : ME q (2^h) 1) (r : Word × Nat) (color : Fin (16*q)) (c : Fin 48) (hc : covered c.val=true)
    (hb16 : color.val%16=c.val%16) (hc3 : q%3=0 → color.val%3=c.val%3)
    (hr : r ∈ labeledWalks adj t root) :
    ∃ pad : Word, (base ++ (r.1 ++ pad)).length = t+181+(q-1)*(h*140) ∧
      ulam (base ++ (r.1 ++ pad)) = true ∧ oddResidue (16*q) (base ++ (r.1 ++ pad)) = color.val := by
  have hroot : root < size := by decide
  obtain ⟨hlen,hreach⟩ := labeled_mem adj t root r hr
  have hs := reach_bound hreach hroot
  obtain ⟨u,hu,hret⟩ := returnWitness r.2 hs
  have hu40 : u.length ≤ 40 := Nat.le_trans hu (okParts r.2 hs).1.2
  obtain ⟨d,a,b,hab⟩ := filler tails u.length hu40 c hc
  let p := ((base ++ (r.1 ++ u)) ++ (repeatPad A a ++ repeatPad B b))
  let x := rawValue 0 p
  let tail := tailBits48 d.val c.val
  have hx6 : x % 6 = 2 := by
    have hpath : Mod3Lift.Path 0 0 (r.1 ++ u) := graphPath (reach_append hreach hret) hroot hroot
    have hr0 := Mod6Lift.root_return hpath
    dsimp [x]
    rw [←residue_is_numeric 0]
    change Mod6Lift.residueAfter 0 p = 2
    simp only [p,Mod6Lift.residue_append]
    rw [show Mod6Lift.residueAfter 0 base = 2 by decide +kernel, ←Mod6Lift.residue_append 2, hr0]
    rw [Mod6Lift.repeat_keeps A (by decide +kernel), Mod6Lift.repeat_keeps B (by decide +kernel)]
  have hx : ME 3 x 2 := by
    unfold ME
    rw [←Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6), hx6]
  have hTail := tails d c hc
  have htail (k : q%3=0) : ME 3 (applyBits 2 tail) color.val := by
    have H : rawValue 2 tail %48=c.val := hTail.2.2.2.2
    rw [raw_eq] at H
    have hM : ME 48 (applyBits 2 tail) c.val := H.trans (Nat.mod_eq_of_lt c.isLt).symm
    exact (modProject hM (by decide)).trans (hc3 k).symm
  obtain ⟨i,hi,j,hj,hval⟩ := reachThroughTail hq ho hh horder tail (fun k => ⟨hx,htail k⟩)
  let wire := switches q h i j ++ tail
  have wlen : wire.length = (q-1)*(h*140) + tail.length := by
    simp only [wire,List.length_append,switchLen hq hh hi hj]
  let p' := repeatPad A a ++ (repeatPad B b ++ wire)
  have hseed := seed_real hf
  have ha := cert.ha
  have hb := cert.hb
  have ht := hTail.1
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
    have hw : (base ++ (r.1 ++ (u ++ p'))).length = t+181+(q-1)*(h*140) := by
      simp only [p',List.length_append,hb33,hlen,wlen]
      have rlen : ∀ w k, (repeatPad w k).length = k*w.length := by
        intro w k
        induction k with
        | zero => simp [repeatPad]
        | succ k ih => simp [repeatPad,ih,Nat.succ_mul,Nat.add_comm]
      rw [rlen,rlen,show A.length = 12 by decide, show B.length = 32 by decide]
      change 148 = u.length + 12*a + 32*b + tail.length at hab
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
      have heven : ME 16 (applyBits x wire) color.val := by
        have ht48 : rawValue 2 tail%48=c.val := hTail.2.2.2.2
        rw [raw_eq] at ht48
        have hM : ME 48 (applyBits 2 tail) c.val := ht48.trans (Nat.mod_eq_of_lt c.isLt).symm
        unfold wire
        rw [applyAppend]
        exact meTrans (sameShortMod _ 2 tail hTail.2.2.2.1) ((modProject hM (by decide)).trans hb16.symm)
      exact (crt16 hq ho hval heven).trans (Nat.mod_eq_of_lt color.isLt)
theorem balanced_of_hex_odd_order (cert : ClosedFacts) {tailBits48 : Nat → Nat → Word}
    (tails : TailFacts tailBits48) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q h n : Nat) (hq : 0<q) (ho : q%2=1) (hh : 0<h) (horder : ME q (2^h) 1) (hn : offset q h ≤ n) :
    ∃ (N : Nat) (family : Fin (16*q) → List Word),
      1142^(n-offset q h) ≤ 1000^(n-offset q h) * N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ oddResidue (16*q) w = color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin (16*q), N ≤ oddCountResidue (16*q) n i.val) := by
  classical
  let t := n-offset q h
  let rs := labeledWalks adj (t+6) root
  have hn4 : 4≤n := by unfold offset at hn; omega
  let tc (color : Fin (16*q)) := Classical.choice (selectTarget q n hn4 color)
  let extension (color : Fin (16*q)) (r : Word × Nat) (hr : r ∈ rs) :=
    hexAccepted cert tails hf he q h (t+6) hq ho hh horder r (tc color).input (tc color).tailColor
      (tc color).hasTail (tc color).lowerBits (tc color).third hr
  let pad (color : Fin (16*q)) (r : Word × Nat) : Word :=
    if hr : r ∈ rs then Classical.choose (extension color r hr) else []
  let orient (color : Fin (16*q)) (w : Word) :=
    if (tc color).doFlip then OddComplement.flip w else w
  let bare (color : Fin (16*q)) := rs.map (fun r => base ++ (r.1 ++ pad color r))
  let family (color : Fin (16*q)) := (bare color).map (orient color)
  have hFamily : ∀ color, (family color).Nodup ∧ (family color).length = rs.length ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ oddResidue (16*q) w = color.val := by
    intro color
    have hBare : (bare color).Nodup := by
      have hh := labeled_padded_nodup adj labels (pad color) (t+6) root
      change (rs.map (fun r => base ++ (r.1 ++ pad color r))).Nodup
      have hmap : rs.map (fun r => base ++ (r.1 ++ pad color r)) =
          (rs.map (fun r => r.1 ++ pad color r)).map (fun w => base ++ w) := by simp [List.map_map]
      rw [hmap,List.Nodup,List.pairwise_map]
      apply hh.imp
      intro a b hne heq
      exact hne (List.append_cancel_left heq)
    refine ⟨?_,by simp [family,bare],?_⟩
    · unfold family
      rw [List.Nodup,List.pairwise_map]
      apply hBare.imp
      intro a b hne heq
      unfold orient at heq
      split at heq
      · exact hne ((OddComplement.eq_flip_iff a b).mp heq)
      · exact hne heq
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
      dsimp only [pad]
      rw [dif_pos hr]
      let w0 : Word := base ++ (r.1 ++ Classical.choose (extension color r hr))
      have H := Classical.choose_spec (extension color r hr)
      change w0.length = _ ∧ ulam w0=true ∧ oddResidue (16*q) w0=(tc color).input.val at H
      change (orient color w0).length=n ∧ ulam (orient color w0)=true ∧ oddResidue (16*q) (orient color w0)=color.val
      have hn0 : w0.length=n := H.1.trans (by dsimp [t,offset] at *; omega)
      have Hout := (tc color).output
      cases hf' : (tc color).doFlip with
      | false =>
        simp only [orient,hf',Bool.false_eq_true, ↓reduceIte] at Hout ⊢
        exact ⟨hn0,H.2.1,H.2.2.trans Hout⟩
      | true =>
        simp only [orient,hf', ↓reduceIte] at Hout ⊢
        refine ⟨(OddComplement.length_flip _).trans hn0, (OddComplement.ulam_flip _).trans H.2.1,?_⟩
        exact (OddComplement.residue_flip (by omega) hn0 (tc color).input.isLt H.2.2).trans Hout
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


#print axioms balanced_of_hex_odd_order
end UlamGrowth.OddHex
