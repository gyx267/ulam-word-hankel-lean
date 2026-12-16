import Std
namespace WeightedWalk
def mass (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + mass w xs
def walks (adj : α → List α) : Nat → α → List α
  | 0, x => [x]
  | n+1, x => (adj x).flatMap (walks adj n)
theorem mass_append (w : α → Nat) (a b : List α) :
    mass w (a ++ b) = mass w a + mass w b := by
  induction a with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_assoc]
theorem flat_mass (w : β → Nat) (f : α → List β) (a : List α) :
    mass w (a.flatMap f) = mass (fun x => mass w (f x)) a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, mass_append, mass, ih]
theorem mass_scale_le (f g : α → Nat) (a : List α) (p q : Nat)
    (h : ∀ x, p * f x ≤ q * g x) :
    p * mass f a ≤ q * mass g a := by
  induction a with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, Nat.mul_add]
    exact Nat.add_le_add (h x) ih
theorem weighted (adj : α → List α) (w : α → Nat) (p q : Nat)
    (h : ∀ x, p * w x ≤ q * mass w (adj x)) (n : Nat) (x : α) :
    p^n * w x ≤ q^n * mass w (walks adj n x) := by
  induction n generalizing x with
  | zero => simp [walks, mass]
  | succ n ih =>
    simp only [walks, flat_mass, Nat.pow_succ]
    calc
      p^n * p * w x = p^n * (p * w x) := Nat.mul_assoc _ _ _
      _ ≤ p^n * (q * mass w (adj x)) := Nat.mul_le_mul_left _ (h x)
      _ = q * (p^n * mass w (adj x)) := by ac_rfl
      _ ≤ q * (q^n * mass (fun y => mass w (walks adj n y)) (adj x)) :=
        Nat.mul_le_mul_left _ (mass_scale_le _ _ _ _ _ ih)
      _ = q^n * q * mass (fun y => mass w (walks adj n y)) (adj x) := by ac_rfl
theorem mass_le_length (w : α → Nat) (M : Nat) (h : ∀ x, w x ≤ M) (a : List α) :
    mass w a ≤ M * a.length := by
  induction a with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, List.length_cons, Nat.mul_succ]
    rw [Nat.add_comm (M * xs.length) M]
    exact Nat.add_le_add (h x) ih
theorem unweighted (adj : α → List α) (w : α → Nat) (p q M : Nat)
    (h : ∀ x, p * w x ≤ q * mass w (adj x)) (hM : ∀ x, w x ≤ M)
    (n : Nat) (x : α) :
    p^n * w x ≤ q^n * M * (walks adj n x).length := by
  have hh := Nat.le_trans (weighted adj w p q h n x)
    (Nat.mul_le_mul_left (q^n) (mass_le_length w M hM (walks adj n x)))
  simpa only [Nat.mul_assoc] using hh
theorem mass_one (a : List α) : mass (fun _ => 1) a = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [mass, ih, Nat.add_comm]
theorem count_succ (adj : α → List α) (n : Nat) (x : α) :
    (walks adj (n+1) x).length =
      mass (fun y => (walks adj n y).length) (adj x) := by
  rw [← mass_one (walks adj (n+1) x), walks, flat_mass]
  simp only [mass_one]
def labeledWalks (adj : α → List (Bool × α)) : Nat → α → List (List Bool × α)
  | 0, x => [([], x)]
  | n+1, x => (adj x).flatMap fun e =>
    (labeledWalks adj n e.2).map fun r => (e.1 :: r.1, r.2)
theorem labeled_mass (adj : α → List (Bool × α)) (w : α → Nat) (p q M : Nat)
    (h : ∀ x, p * w x ≤ q * mass (fun e : Bool × α => w e.2) (adj x))
    (hM : ∀ x, w x ≤ M) (n : Nat) (x : α) :
    p^n * w x ≤ q^n * M * (labeledWalks adj n x).length := by
  have recCount (n : Nat) (x : α) :
      (labeledWalks adj n x).length = (walks (fun y => (adj y).map Prod.snd) n x).length := by
    have mass_map {β γ : Type _} (g : β → γ) (f : γ → Nat) (ys : List β) :
        mass f (ys.map g) = mass (fun y => f (g y)) ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [mass, ih]
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [count_succ, mass_map]
      simp only [labeledWalks]
      rw [← mass_one, flat_mass]
      simp only [mass_one, List.length_map, ih]
  rw [recCount]
  apply unweighted _ w p q M _ hM
  intro y
  have aux (ls : List (Bool × α)) : mass w (ls.map Prod.snd) = mass (fun e => w e.2) ls := by
    induction ls with
    | nil => rfl
    | cons a as ih => simp [mass, ih]
  rw [aux]
  exact h y
theorem labeled_pairwise (adj : α → List (Bool × α))
    (h : ∀ x, (adj x).Pairwise (fun a b => a.1 ≠ b.1)) (n : Nat) (x : α) :
    (labeledWalks adj n x).Pairwise (fun a b => a.1 ≠ b.1) := by
  induction n generalizing x with
  | zero => simp [labeledWalks]
  | succ n ih =>
    rw [labeledWalks, List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      apply (ih a.2).imp
      intro u v hne he
      exact hne (List.cons.inj he).2
    · apply (h x).imp
      intro a b hne u hu v hv he
      obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
      exact hne (List.cons.inj he).1
theorem labeled_nodup (adj : α → List (Bool × α))
    (h : ∀ x, (adj x).Pairwise (fun a b => a.1 ≠ b.1)) (n : Nat) (x : α) :
    ((labeledWalks adj n x).map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact labeled_pairwise adj h n x
inductive Reach (adj : α → List (Bool × α)) : α → List Bool → α → Prop
  | nil (x : α) : Reach adj x [] x
  | cons (x y z : α) (b : Bool) (bs : List Bool)
      (he : (b,y) ∈ adj x) (hr : Reach adj y bs z) : Reach adj x (b::bs) z
theorem labeled_mem (adj : α → List (Bool × α)) (n : Nat) (x : α)
    (r : List Bool × α) (h : r ∈ labeledWalks adj n x) :
    r.1.length = n ∧ Reach adj x r.1 r.2 := by
  induction n generalizing x r with
  | zero =>
    simp only [labeledWalks, List.mem_singleton] at h
    subst r
    exact ⟨rfl, Reach.nil x⟩
  | succ n ih =>
    rw [labeledWalks, List.mem_flatMap] at h
    obtain ⟨a, ha, hr⟩ := h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlen, hreach⟩ := ih a.2 t ht
    exact ⟨congrArg Nat.succ hlen, Reach.cons _ _ _ _ _ ha hreach⟩
theorem labeled_padded_nodup (adj : α → List (Bool × α))
    (h : ∀ x, (adj x).Pairwise (fun a b => a.1 ≠ b.1))
    (pad : (List Bool × α) → List Bool) (n : Nat) (x : α) :
    ((labeledWalks adj n x).map (fun r => r.1 ++ pad r)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  have aux (rs : List (List Bool × α)) (hlen : ∀ a ∈ rs, a.1.length = n)
      (pw : rs.Pairwise (fun a b => a.1 ≠ b.1)) :
      rs.Pairwise (fun a b => a.1 ++ pad a ≠ b.1 ++ pad b) := by
    induction rs with
    | nil => simp
    | cons a as ih =>
      rw [List.pairwise_cons] at pw ⊢
      refine ⟨?_, ih (fun p hp => hlen p (List.mem_cons_of_mem _ hp)) pw.2⟩
      intro b hb he
      have e := congrArg (List.take n) he
      rw [List.take_left' (hlen a List.mem_cons_self),
        List.take_left' (hlen b (List.mem_cons_of_mem _ hb))] at e
      exact pw.1 b hb e
  exact aux _ (fun a ha => (labeled_mem adj n x a ha).1) (labeled_pairwise adj h n x)
-- Parallel edges are counted twice; paths with no outgoing edge die.
example : (walks (fun (_ : Unit) => [(), ()]) 3 ()).length = 8 := by decide
example : (walks (fun (_ : Unit) => []) 3 ()).length = 0 := by decide
#print axioms weighted
#print axioms unweighted
#print axioms labeled_mass
#print axioms labeled_nodup
#print axioms labeled_mem
#print axioms labeled_padded_nodup
end WeightedWalk
