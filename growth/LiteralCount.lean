import Growth
namespace UlamGrowth

theorem words_pairwise (n : Nat) : (words n).Pairwise (· ≠ ·) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.pairwise_append]
    constructor
    · rw [List.pairwise_map]
      apply ih.imp
      intro a b hne h
      exact hne (List.cons.inj h).2
    · constructor
      · rw [List.pairwise_map]
        apply ih.imp
        intro a b hne h
        exact hne (List.cons.inj h).2
      · intro a ha b hb he
        obtain ⟨a',_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
        cases (List.cons.inj he).1

theorem acceptedWords_spec (n : Nat) :
    ((words n).filter ulam).Nodup ∧ ∀ w : Word, w ∈ (words n).filter ulam ↔
      w.length = n ∧ ulam w = true := by
  constructor
  · exact (words_pairwise n).filter _
  · intro w
    rw [List.mem_filter,words_mem]

#print axioms acceptedWords_spec
end UlamGrowth

