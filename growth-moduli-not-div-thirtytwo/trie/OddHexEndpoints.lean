import OddHexCore
import OddDoubleEndpoints

namespace UlamGrowth.OddHex

open OddUlamCandidate
open UlamGrowthAssembly
open Odd (ClosedFacts oddResidue oddCountResidue)
open OddDouble (BalancedBound)

theorem hex_of_certificates (cert : ClosedFacts) {tailBits48 : Nat → Nat → Word}
    (tails : TailFacts tailBits48) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q : Nat) (hqo : q%2=1) :
    BalancedBound (16*q) (187+(q-1)*(q*140)) := by
  obtain ⟨h,hh,hq',hn⟩ := pow_order (by omega : 0<q) hqo
  refine ⟨offset q h, ?_, ?_⟩
  · unfold offset
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (q-1) (Nat.mul_le_mul_right 140 hq')) 187
  · intro n hn'
    exact balanced_of_hex_odd_order cert tails hf he q h n (by omega) hqo hh hn hn'

theorem project_bound {m M L : Nat} (hle : m≤M) (hdvd : m ∣ M) :
    BalancedBound M L → BalancedBound m L := by
  classical
  rintro ⟨off,hOff,h⟩
  refine ⟨off,hOff,?_⟩
  intro n hn
  obtain ⟨N, fam, hN, hFam, hDisjoint, _⟩ := h n hn
  let lift (i : Fin m) : Fin M := ⟨i.val,Nat.lt_of_lt_of_le i.isLt hle⟩
  have hLift : ∀ {i j}, lift i = lift j → i = j := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin M => x.val) hij)
  let fam' (i : Fin m) := fam (lift i)
  have hMem : ∀ i (w : Word), w ∈ fam' i → w.length=n ∧ ulam w=true ∧ oddResidue m w=i.val := by
    intro i w hw
    obtain ⟨hLen,hU,hRes⟩ := (hFam (lift i)).2.2 w hw
    refine ⟨hLen,hU,?_⟩
    unfold oddResidue at hRes ⊢
    rw [←Nat.mod_mod_of_dvd _ hdvd,hRes]
    exact Nat.mod_eq_of_lt i.isLt
  refine ⟨N,fam',hN,?_,?_,?_⟩
  · intro i
    exact ⟨(hFam (lift i)).1,(hFam (lift i)).2.1, fun w hw => hMem i w hw⟩
  · intro i j hij w hi hj
    exact hDisjoint (lift i) (lift j) (fun e => hij (hLift e)) w hi hj
  · intro i
    rw [←(hFam (lift i)).2.1]
    unfold oddCountResidue
    apply subset_length_of_nodup (hFam (lift i)).1
    intro w hw
    obtain ⟨hl,hu,hr⟩ := hMem i w hw
    apply List.mem_filter.mpr
    exact ⟨(words_mem n w).mpr hl,by simp [hu,hr]⟩

def oddPartUpToSixteen (m : Nat) :=
  if m%2=1 then m else if (m/2)%2=1 then m/2 else if (m/4)%2=1 then m/4 else if (m/8)%2=1 then m/8 else m/16

theorem not_dvd_thirtytwo_of_certificates (cert : ClosedFacts) {tailBits48 : Nat → Nat → Word}
    (tails : TailFacts tailBits48) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (m : Nat) (hm : m%32≠0) :
    BalancedBound m (187+(oddPartUpToSixteen m-1)*(oddPartUpToSixteen m*140)) := by
  let q := oddPartUpToSixteen m
  have hCases : q%2=1 ∧ (m=q ∨ m=2*q ∨ m=4*q ∨ m=8*q ∨ m=16*q) := by
    unfold q oddPartUpToSixteen
    split
    · exact ⟨by omega,Or.inl rfl⟩
    split
    · exact ⟨by omega,Or.inr (Or.inl (by omega))⟩
    split
    · exact ⟨by omega,Or.inr (Or.inr (Or.inl (by omega)))⟩
    split
    · exact ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
    exact ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
  have hL : m ≤ 16*q := by rcases hCases.2 with h|h|h|h|h <;> omega
  have hD : m ∣ 16*q := by
    rcases hCases.2 with h|h|h|h|h
    · exact ⟨16,by omega⟩
    · exact ⟨8,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  exact project_bound hL hD (hex_of_certificates cert tails hf he q hCases.1)

#print axioms not_dvd_thirtytwo_of_certificates

end UlamGrowth.OddHex
