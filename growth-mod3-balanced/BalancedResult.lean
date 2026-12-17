import BalancedSuffix

namespace UlamGrowth.BalancedSuffix
open UlamGrowthAssembly WeightedWalk

def countMod3 (n r : Nat) : Nat :=
  ((words n).filter (fun w => ulam w && decide (residue w = r))).length

/-- A witnessed subset, not an assertion about the frequencies in the whole Ulam language. -/
theorem assemble_complete (hf2 : fast = ulam) (hf : UlamGrowth.fast = ulam)
    (he : EdgeSound) (n : Nat) (hn : 153 ≤ n) :
    ∃ (N : Nat) (family : Fin 3 → List Word),
      1142^(n-153) ≤ 1000^(n-153) * N ∧
      (∀ color, (family color).Nodup ∧ (family color).length = N ∧
        ∀ w ∈ family color, w.length = n ∧ ulam w = true ∧ residue w = color.val) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ family i → w ∉ family j) ∧
      (∀ i : Fin 3, N ≤ countMod3 n i.val) := by
  obtain ⟨N, family, hN, hFamily⟩ := balanced_under_certificates hf2 hf he labels (n-153)
  rw [show n-153+153=n by omega] at hFamily
  refine ⟨N,family,hN,hFamily,?_,?_⟩
  · intro i j h w hw hi
    have he := (hFamily i).2.2 w hw
    have hj := (hFamily j).2.2 w hi
    exact h (Fin.ext (he.2.2.symm.trans hj.2.2))
  · intro i
    rw [← (hFamily i).2.1]
    unfold countMod3
    apply subset_length_of_nodup (hFamily i).1
    intro w hw
    obtain ⟨hl,hu,hr⟩ := (hFamily i).2.2 w hw
    apply List.mem_filter.mpr
    exact ⟨(words_mem n w).mpr hl,by simp [hu,hr]⟩

#print axioms assemble_complete
end UlamGrowth.BalancedSuffix
