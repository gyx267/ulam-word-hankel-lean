import OddComplement

namespace UlamGrowth.OddHex
open OddUlamCandidate
open OddComplement (mate mate_add mate_involution)

def selected : List Nat :=
  [0,2,3,5,6,8,9,11,12,14,15,17,18,20,21,23,24,26,27,29,30,32,33,35,36,38,39,41,42,44,45,47]
def covered (r : Nat) : Bool := selected.contains r

def lowRep (r : Fin 16) : Fin 48 :=
  ⟨([0,17,2,3,20,5,6,23,8,9,26,11,12,29,14,15] : List Nat)[r.val]!, by
    have H : ∀ a : Fin 16, ([0,17,2,3,20,5,6,23,8,9,26,11,12,29,14,15] : List Nat)[a.val]! < 48 := by decide +kernel
    exact H r⟩

private theorem lowRepOK : ∀ r, covered (lowRep r).val=true ∧ (lowRep r).val%16=r.val := by decide +kernel

private theorem evenOK : ∀ r : Fin 48,
    covered r.val=false → covered ((63-r.val)%48)=true := by decide +kernel
private theorem oddOK : ∀ r : Fin 48,
    covered r.val=false → covered ((79-r.val)%48)=true := by decide +kernel

private theorem pow48 : ∀ k : Nat, 2^(k+4)%48 = if k%2=0 then 16 else 32 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+4=k+4+1 by omega,Nat.pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

private theorem powSub48 {n : Nat} (hn : 4≤n) :
    (2^n-1)%48 = if (n-4)%2=0 then 15 else 31 := by
  have hp := pow48 (n-4)
  rw [show n-4+4=n by omega] at hp
  have hpPos : 0 < 2^n := Nat.two_pow_pos n
  by_cases h : (n-4)%2=0 <;> simp [h] at hp ⊢ <;> omega

private theorem mate_project {m n r : Nat} (hr : r<m) (hd : 48 ∣ m) :
    mate m n r%48=mate 48 n (r%48) := by
  have h0 : ME 48 (mate m n r+r) (2^n-1) := modProject (mate_add hr) hd
  have h1 := mate_add (m := 48) (n := n) (r := r%48) (Nat.mod_lt _ (by decide : 0<48))
  have h2 : ME 48 (mate 48 n (r%48)+r) (2^n-1) :=
    meTrans (meAdd (meRfl _ _) (meSymm (meMod 48 r))) h1
  have h3 := cancelAdd (by decide : 0<48) (meTrans h0 (meSymm h2))
  exact h3.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

structure TargetChoice (q n : Nat) (r : Fin (16*q)) where
  input : Fin (16*q)
  tailColor : Fin 48
  doFlip : Bool
  hasTail : covered tailColor.val=true
  lowerBits : input.val%16=tailColor.val%16
  third : q%3=0 → input.val%3=tailColor.val%3
  output : (if doFlip then mate (16*q) n input.val else input.val)=r.val

theorem selectTarget (q n : Nat) (hn : 4≤n) (r : Fin (16*q)) :
    Nonempty (TargetChoice q n r) := by
  have hq : 0<16*q := Nat.zero_lt_of_lt r.isLt
  by_cases ht : q%3=0
  · have hd : 48 ∣ 16*q := ⟨q/3,by omega⟩
    let c : Fin 48 := ⟨r.val%48,Nat.mod_lt _ (by decide)⟩
    by_cases hc : covered c.val=true
    · refine ⟨⟨r,c,false,hc,?_,?_,rfl⟩⟩
      · exact (Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 48)).symm
      · intro _; exact (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 48)).symm
    · let j : Fin (16*q) := ⟨mate (16*q) n r.val,Nat.mod_lt _ hq⟩
      let e : Fin 48 := ⟨j.val%48,Nat.mod_lt _ (by decide)⟩
      have he : e.val=mate 48 n c.val := mate_project r.isLt hd
      have hn' : covered e.val = true := by
        rw [he]
        unfold mate
        rw [powSub48 hn]
        have hf : covered c.val = false := by cases hc' : covered c.val <;> simp_all
        split
        · exact evenOK c hf
        · exact oddOK c hf
      refine ⟨⟨j,e,true,hn',?_,?_,?_⟩⟩
      · exact (Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 48)).symm
      · intro _; exact (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 48)).symm
      · exact mate_involution hq r.isLt
  · let j : Fin 16 := ⟨r.val%16,Nat.mod_lt _ (by decide)⟩
    refine ⟨⟨r, lowRep j, false, (lowRepOK j).1, (lowRepOK j).2.symm, ?_, rfl⟩⟩
    intro H
    exact False.elim (ht H)

#print axioms selectTarget
end UlamGrowth.OddHex
