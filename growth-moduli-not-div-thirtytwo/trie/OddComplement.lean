import OddUlamAssembly

namespace UlamGrowth.OddComplement
open OddUlamCandidate

def flip (w : Word) : Word := w.map Bool.not

@[simp] theorem length_flip (w : Word) : (flip w).length = w.length := by
  simp [flip]
@[simp] theorem flip_flip (w : Word) : flip (flip w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [flip] at ih ⊢; exact ih

theorem eq_flip_iff (a b : Word) : flip a = flip b ↔ a=b := by
  constructor
  · intro h
    simpa using congrArg flip h
  · exact congrArg flip

theorem ulam_flip (w : Word) : ulam (flip w)=ulam w := by
  rw [ulam_rule (flip w),ulam_rule w,length_flip]
  split
  · rfl
  congr 1
  apply List.countP_congr
  intro i hi
  unfold evalCut
  simp only [length_flip]
  split
  · rename_i hl
    have ha : (w.take (w.length-(i+1))).length<w.length := by simp; omega
    have hb : (w.drop (w.length-(i+1))).length<w.length := by simp; omega
    have hta : (flip w).take (w.length-(i+1)) = flip (w.take (w.length-(i+1))) := by
      simp [flip,List.map_take]
    have htb : (flip w).drop (w.length-(i+1)) = flip (w.drop (w.length-(i+1))) := by
      simp [flip,List.map_drop]
    rw [hta,htb,ulam_flip (w.take (w.length-(i+1))),ulam_flip (w.drop (w.length-(i+1)))]
    simp [Ne,eq_flip_iff]
  · rfl
termination_by w.length

theorem value_flip_sum (w : Word) : value (flip w)+value w+1=2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [flip,value,bit,Nat.pow_succ] at ih ⊢ <;> omega

theorem rawAsValue (w : Word) : Odd.rawValue 0 w = value w := by
  have h (a : Nat) : Odd.rawValue a w = applyBits a w := by
    induction w generalizing a with
    | nil => simp [Odd.rawValue,applyBits,value]
    | cons b w ih =>
      rw [Odd.rawValue,ih]
      have hb : bit b = Mod3Lift.bit b := by cases b <;> rfl
      simp only [applyBits,value,List.length_cons,Nat.pow_succ,Nat.add_mul,hb]
      ac_rfl
  simpa [applyBits] using h 0

theorem raw_flip_sum (w : Word) :
    Odd.rawValue 0 (flip w)+Odd.rawValue 0 w=2^w.length-1 := by
  simp only [rawAsValue]
  have h := value_flip_sum w
  omega

def mate (m n r : Nat) := (((2^n-1)%m+m)-r)%m

theorem mate_add {m n r : Nat} (hr : r<m) :
    ME m (mate m n r+r) (2^n-1) := by
  have hle : r ≤ (2^n-1)%m+m := by omega
  unfold mate ME
  rw [Nat.mod_add_mod, Nat.sub_add_cancel hle]
  rw [Nat.add_mod_right, Nat.mod_mod]

theorem residue_flip {m n r : Nat} {w : Word} (hm : 0<m) (hn : w.length=n)
    (hr : r<m) (hw : Odd.oddResidue m w=r) :
    Odd.oddResidue m (flip w)=mate m n r := by
  have hs := raw_flip_sum w
  rw [hn] at hs
  have h1 : ME m (Odd.rawValue 0 w) r := by
    unfold ME
    rw [←Odd.oddResidue,hw,Nat.mod_eq_of_lt hr]
  have hh : ME m (Odd.rawValue 0 (flip w)+r) (2^n-1) := by
    have ht := meAdd (meRfl m (Odd.rawValue 0 (flip w))) (meSymm h1)
    simpa [hs] using ht
  have h2 := cancelAdd hm (meTrans hh (meSymm (mate_add hr)))
  exact h2.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hm))

theorem mate_involution {m n r : Nat} (hm : 0<m) (hr : r<m) :
    mate m n (mate m n r)=r := by
  have hz : mate m n r<m := Nat.mod_lt _ hm
  have ht : ME m (mate m n (mate m n r)+mate m n r) (r+mate m n r) := by
    exact (mate_add hz).trans (by simpa [Nat.add_comm] using meSymm (mate_add hr))
  have h := cancelAdd hm ht
  unfold ME at h
  have hz2 : mate m n (mate m n r)<m := Nat.mod_lt _ hm
  simpa only [Nat.mod_eq_of_lt hz2,Nat.mod_eq_of_lt hr] using h

#print axioms ulam_flip
#print axioms residue_flip
end UlamGrowth.OddComplement
