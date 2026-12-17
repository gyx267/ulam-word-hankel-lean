import Growth

namespace UlamGrowth.TerminalTrie

/-- Candidate data; no semantic constraint is trusted until its local check passes. -/
structure Node where
  path : Word
  target : State
  parent : Nat
  bit : Bool

instance : Inhabited Node := ⟨⟨[],⟨[],[]⟩,0,false⟩⟩

def localCheck (ul : Word → Bool) (k : Nat) (node : Nat → Node) (i : Nat) : Prop :=
  let x := node i
  let p := node x.parent
  x.parent<i ∧ x.path=p.path++[x.bit] ∧ stepWith ul k p.target x.bit=some x.target

instance (ul : Word → Bool) (k : Nat) (node : Nat → Node) (i : Nat) :
    Decidable (localCheck ul k node i) := by unfold localCheck; infer_instance

theorem snoc (ul : Word→Bool) (k : Nat) (s : State) (w : Word) (b : Bool) :
    followWith ul k s (w++[b]) =
      (followWith ul k s w).bind (fun t => stepWith ul k t b) := by
  induction w generalizing s with
  | nil =>
    simp [followWith]
  | cons a as ih =>
    simp [followWith,ih,Option.bind_assoc]

theorem sound (ul : Word→Bool) (k n : Nat) (root : State) (get : Nat→Node)
    (hroot : (get 0).path=[] ∧ (get 0).target=root)
    (h : ∀ i, 0<i → i<n → localCheck ul k get i) :
    ∀ i, i<n → followWith ul k root (get i).path = some (get i).target := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i=0
    · subst i; simp [hroot,followWith]
    · obtain ⟨hpar,hpath,hs⟩ := h i (by omega) hi
      have hP := ih (get i).parent hpar (by omega)
      rw [hpath,snoc,hP,Option.some_bind]
      exact hs

#print axioms sound
end UlamGrowth.TerminalTrie
