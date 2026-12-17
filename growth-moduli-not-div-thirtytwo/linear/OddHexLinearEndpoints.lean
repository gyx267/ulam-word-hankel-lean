import OddHexLinearCore
import OddHexEndpoints

namespace UlamGrowth.OddHexLinear
open UlamGrowthAssembly
open Odd (ClosedFacts)
open OddHex (TailFacts oddPartUpToSixteen project_bound)
open OddDouble (BalancedBound)

theorem hex_linear_of_certificates (cert : ClosedFacts) {tailBits48 : Nat → Nat → Word}
    (tails : TailFacts tailBits48) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (q : Nat) (hqo : q%2=1) :
    BalancedBound (16*q) (187+140*(q-1)) := by
  refine ⟨offset q, by unfold offset; omega, ?_⟩
  intro n hn'
  exact balanced_of_hex_linear cert tails hf he q n (by omega) hqo hn'

theorem not_dvd_thirtytwo_linear_of_certificates (cert : ClosedFacts) {tailBits48 : Nat → Nat → Word}
    (tails : TailFacts tailBits48) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (m : Nat) (hm : m%32≠0) :
    BalancedBound m (187+140*(oddPartUpToSixteen m-1)) := by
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
  exact project_bound hL hD (hex_linear_of_certificates cert tails hf he q hCases.1)

#print axioms not_dvd_thirtytwo_linear_of_certificates
end UlamGrowth.OddHexLinear
