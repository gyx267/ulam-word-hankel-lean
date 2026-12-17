import FixedQCertificates
namespace UlamGrowth.FixedQ
open UlamWeightedSCC UlamGrowthAssembly WeightedWalk
open BalancedSix (A B tailBits rawValue residue_is_numeric)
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


theorem eval_append (q v : Nat) (a b : Word) : eval q v (a++b) = eval q (eval q v a) b := by
  exact List.foldl_append ..

theorem eval_eq (q v : Nat) (w : Word) : eval q (v%q) w = rawValue v w %q := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    simp only [eval,List.foldl_cons,rawValue]
    change eval q ((2*(v%q)+digit b)%q) w = _
    rw [show (2*(v%q)+digit b)%q = (2*v+Mod3Lift.bit b)%q by
      have h : digit b = Mod3Lift.bit b := by cases b <;> rfl
      rw [h,Nat.add_mod,Nat.mul_mod]
      simp [← Nat.mul_mod]]
    exact ih _

theorem repeat_len (w : Word) (k : Nat) : (repeatPad w k).length = k*w.length := by
  induction k with
  | zero => simp [repeatPad]
  | succ k ih => simp [repeatPad, ih, Nat.succ_mul, Nat.add_comm]

theorem follow_repeat (w : Word) (h : follow 13 s0 w = some s0) (k : Nat) :
    follow 13 s0 (repeatPad w k) = some s0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatPad,follow_append,h]; exact ih

def residuesOK (q x : Nat) : Prop := q=9 → x%3=2
def tailColor (q r : Nat) := if q=9 then r%3 else 0

def SwitchOK (q slots : Nat) : Prop :=
  ∀ (d : Fin 4) (x r : Fin q), residuesOK q x.val →
    ∃ k ≤ slots, eval q x.val (switch slots k ++ tailBits d.val (tailColor q r.val)) = r.val

theorem sw5 : SwitchOK 5 4 := by
  intro d x r _
  obtain ⟨k,hk,he⟩ := List.any_eq_true.mp (q5 d x r)
  exact ⟨k,by have := List.mem_range.mp hk; omega,by simpa [suffix,tailColor] using he⟩
theorem sw7 : SwitchOK 7 6 := by
  intro d x r _
  obtain ⟨k,hk,he⟩ := List.any_eq_true.mp (q7 d x r)
  exact ⟨k,by have := List.mem_range.mp hk; omega,by simpa [suffix,tailColor] using he⟩
theorem sw9 : SwitchOK 9 2 := by
  intro d x r h
  obtain ⟨k,hk,he⟩ := List.any_eq_true.mp (q9 d x r (h rfl))
  exact ⟨k,by have := List.mem_range.mp hk; omega,by simpa [suffix,tailColor] using he⟩

private theorem filler (r : Nat) (hr : r ≤ 40) (c : Fin 6) :
    ∃ (d : Fin 4) (a b : Nat), 116 = r+12*a+32*b+(tailBits d.val c.val).length := by
  let d : Fin 4 := ⟨(116-r)%4,by omega⟩
  let e := (tailBits d.val c.val).length
  have he : e ≤ lenFor d.val ∧ e%4=d.val := ⟨(checkedTail d c).2.1,(checkedTail d c).2.2.1⟩
  have hval : d.val=(116-r)%4 := rfl
  have hcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  have habq : 14 ≤ (116-r-e)/4 := by
    rcases hcases with h|h|h|h <;> simp [lenFor,h] at he <;> omega
  obtain ⟨a,b,hab⟩ := padSemigroup ((116-r-e)/4) habq
  exact ⟨d,a,b,by omega⟩

def residue (q : Nat) (w : Word) := rawValue 0 w % q

private theorem accepted (hf2 : BalancedSix.fast = ulam) (hf : UlamGrowth.fast = ulam) (he : EdgeSound)
    (q slots t : Nat) (hq : 0 < q) (sw : SwitchOK q slots)
    (r : Word × Nat) (color : Fin q)
    (hr : r ∈ labeledWalks adj t root) :
    ∃ pad : Word, (base ++ (r.1 ++ pad)).length = t+149+96*slots ∧
      ulam (base ++ (r.1 ++ pad)) = true ∧ residue q (base ++ (r.1 ++ pad)) = color.val := by
  have hroot : root < size := by decide
  obtain ⟨hlen,hreach⟩ := labeled_mem adj t root r hr
  have hs := reach_bound hreach hroot
  obtain ⟨u,hu,hret⟩ := returnWitness r.2 hs
  have hu40 : u.length ≤ 40 := Nat.le_trans hu (okParts r.2 hs).1.2
  let c : Fin 6 := ⟨tailColor q color.val, by unfold tailColor; split <;> omega⟩
  obtain ⟨d,a,b,hab⟩ := filler u.length hu40 c
  let p := ((base ++ (r.1 ++ u)) ++ (repeatPad A a ++ repeatPad B b))
  let x : Fin q := ⟨residue q p, Nat.mod_lt _ hq⟩
  have hguard : residuesOK q x.val := by
    intro h
    have hpath : Mod3Lift.Path 0 0 (r.1 ++ u) := graphPath (reach_append hreach hret) hroot hroot
    have hr0 := Mod6Lift.root_return hpath
    have hm : rawValue 0 p % 6 = 2 := by
      rw [←residue_is_numeric 0]
      change Mod6Lift.residueAfter 0 p = 2
      simp only [p,Mod6Lift.residue_append]
      rw [show Mod6Lift.residueAfter 0 base = 2 by decide +kernel, ←Mod6Lift.residue_append 2, hr0]
      rw [Mod6Lift.repeat_keeps A (by decide +kernel), Mod6Lift.repeat_keeps B (by decide +kernel)]
    change (rawValue 0 p % q)%3=2
    rw [h,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), ← Nat.mod_mod_of_dvd (rawValue 0 p) (by decide : 3 ∣ 6),hm]
  obtain ⟨k,hk,hval⟩ := sw d x color hguard
  let wire := switch slots k ++ tailBits d.val c.val
  have wlen : wire.length = 96*slots + (tailBits d.val c.val).length := by
    simp only [wire,switch,List.length_append,repeat_len,lengths.1,lengths.2]
    omega
  let p' := repeatPad A a ++ (repeatPad B b ++ wire)
  have hseed := seed_real hf
  have ha := fastA
  have hb := fastB
  rw [hf2,followWith_original] at ha hb
  have hX : follow 13 s0 X = some s0 := follow_repeat A ha 8
  have hY : follow 13 s0 Y = some s0 := follow_repeat B hb 3
  have ht := (checkedTail d c).1
  rw [hf2,followWith_original] at ht
  cases hz : follow 13 s0 (tailBits d.val c.val) with
  | none => simp [hz] at ht
  | some z =>
    have hacc : z.flags[11]! = true := by simpa [hz] using ht
    have hp' : follow 13 s0 p' = some z := by
      simp only [p',wire,switch,follow_append,follow_repeat _ ha,follow_repeat _ hb,
        follow_repeat _ hX,follow_repeat _ hY,hz,Option.some_bind]
    have hsr : state 13 base = decode (row root).bits := by rw [hseed]; rfl
    have hrun : follow 13 (state 13 base) ((r.1 ++ u) ++ p') = some z := by
      rw [follow_append,hsr,follows he (reach_append hreach hret)]
      exact hp'
    have hs13 : Safe 13 base := safe_cutoff_mono (by decide : 11 ≤ 13) (old_safe hf)
    obtain ⟨_,hstate⟩ := follow_sound (by decide : 3 ≤ 13) (by decide : 2*13-2 ≤ base.length) hs13 hrun
    have hb33 : base.length = 33 := by decide
    have hw : (base ++ (r.1 ++ (u ++ p'))).length = t+149+96*slots := by
      simp only [p',List.length_append,hb33,hlen,repeat_len,wlen]
      rw [show A.length = 12 by decide, show B.length = 32 by decide]
      omega
    refine ⟨u ++ p',hw,?_,?_⟩
    · have hl : 2*13-2 ≤ (base ++ (r.1 ++ (u ++ p'))).length := by omega
      rw [←state_accepts (by decide : 2 ≤ 13) hl]
      rw [show state 13 (base ++ (r.1 ++ (u ++ p'))) = z by simpa only [List.append_assoc] using hstate]
      exact hacc
    · have hword : base ++ (r.1 ++ (u ++ p')) = p ++ wire := by simp [p,p',List.append_assoc]
      rw [hword]
      have ep (w : Word) : eval q 0 w = residue q w := by simpa [residue] using eval_eq q 0 w
      rw [←ep,eval_append,ep]
      exact hval

def countResidue (q n r : Nat) : Nat :=
  ((words n).filter (fun w => ulam w && decide (residue q w = r))).length

theorem balanced_of_switch (hf2 : BalancedSix.fast = ulam) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q slots n : Nat) (hq : 0 < q) (hn : 155+96*slots ≤ n) (sw : SwitchOK q slots) :
    ∃ (N : Nat) (family : Fin q → List Word),
      1142^(n-(155+96*slots)) ≤ 1000^(n-(155+96*slots)) * N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ residue q w = color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin q, N ≤ countResidue q n i.val) := by
  classical
  let t := n-(155+96*slots)
  let rs := labeledWalks adj (t+6) root
  let pad (color : Fin q) (r : Word × Nat) : Word :=
    if hr : r ∈ rs then Classical.choose (accepted hf2 hf he q slots (t+6) hq sw r color hr) else []
  let family (color : Fin q) := rs.map (fun r => base ++ (r.1 ++ pad color r))
  have hFamily : ∀ color, (family color).Nodup ∧ (family color).length = rs.length ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ residue q w = color.val := by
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
      have H := Classical.choose_spec (accepted hf2 hf he q slots (t+6) hq sw r color hr)
      exact ⟨H.1.trans (by dsimp [t]; omega),H.2⟩
  refine ⟨rs.length,family,?_,hFamily,?_,?_⟩
  · have hm := labeled_mass adj wt 1142 1000 100000000 wtStep wtBound (t+6) root
    rw [show wt root = 49872505 by decide] at hm
    exact UlamPadding.remove_weight _ _ hm
  · intro i j h w hw hi
    exact h (Fin.ext (((hFamily i).2.2 w hw).2.2.symm.trans ((hFamily j).2.2 w hi).2.2))
  · intro i
    rw [← (hFamily i).2.1]
    unfold countResidue
    apply subset_length_of_nodup (hFamily i).1
    intro w hw
    obtain ⟨hl,hu,hr⟩ := (hFamily i).2.2 w hw
    apply List.mem_filter.mpr
    exact ⟨(words_mem n w).mpr hl,by simp [hu,hr]⟩

end UlamGrowth.FixedQ
