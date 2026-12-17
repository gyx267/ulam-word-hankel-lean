import OddSwitchArithmetic
namespace OddUlamCandidate.Linear

def series (q ell : Nat) : Nat → List Nat
  | 0 => [0]
  | k+1 =>
    let prev := series q ell k
    prev ++ prev.map (fun r => (r+2^(ell*k))%q)

def distinct (q : Nat) (xs : List Nat) : List Nat := (List.range q).filter (· ∈ xs)

private theorem md {q r : Nat} {xs : List Nat} : r ∈ distinct q xs ↔ r<q ∧ r∈xs := by
  simp [distinct]

private theorem nd (q : Nat) (xs : List Nat) : (distinct q xs).Nodup :=
  List.Pairwise.filter _ List.nodup_range

private theorem subLen {xs ys : List Nat} (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∈ ys := hs List.mem_cons_self
    have hh : as ⊆ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hn.1 (e ▸ hx)
      rw [List.mem_erase_of_ne hne]
      exact hs (List.mem_cons_of_mem _ hx)
    have hle := ih hn.2 hh
    rw [List.length_erase_of_mem ha] at hle
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem monoSeries {q ell k : Nat} : series q ell k ⊆ series q ell (k+1) := by
  intro r hr
  simp only [series,List.mem_append]
  exact Or.inl hr

private theorem zero_mem (q ell k : Nat) : 0 ∈ series q ell k := by
  induction k with
  | zero => simp [series]
  | succ k ih => exact monoSeries ih

private theorem translated {q ell k r : Nat} (hr : r ∈ series q ell k) :
    (r+2^(ell*k))%q ∈ series q ell (k+1) := by
  simp only [series,List.mem_append]
  exact Or.inr (List.mem_map_of_mem hr)

private theorem shiftGrowth {q ell k r : Nat} (hq : 0<q) (hodd : q%2=1)
    (hr : r<q) (hn : r∉series q ell k) :
    ∃ b, b<q ∧ b∈series q ell (k+1) ∧ b∉series q ell k := by
  classical
  apply Classical.byContradiction
  intro HH
  have H : ∀ b, b<q → b∈series q ell (k+1) → b∈series q ell k := by
    intro b hb hb1
    apply Classical.byContradiction
    intro hb0
    exact HH ⟨b,hb,hb1,hb0⟩
  have hstep : ∀ a ∈ series q ell k, (a+2^(ell*k))%q ∈ series q ell k := by
    intro a ha
    exact H _ (Nat.mod_lt _ hq) (translated ha)
  have allS (t : Nat) : (t*2^(ell*k))%q ∈ series q ell k := by
    induction t with
    | zero => simp [zero_mem]
    | succ t ih =>
      rw [Nat.succ_mul, ←Nat.mod_add_mod]
      exact hstep _ ih
  have hinv : ME q (2^(ell*k) * i2 q^(ell*k)) 1 := by
    simpa only [Nat.mul_pow,Nat.one_pow] using mePow (inv2 hodd) (ell*k)
  have hw : ME q ((r*i2 q^(ell*k))*2^(ell*k)) r := by
    rw [Nat.mul_assoc,Nat.mul_comm (i2 q^(ell*k))]
    simpa only [Nat.mul_one] using meMul (meRfl q r) hinv
  have hh := allS (r*i2 q^(ell*k))
  unfold ME at hw
  rw [hw,Nat.mod_eq_of_lt hr] at hh
  exact hn hh

private theorem smallWhenMissing {q ell k r : Nat} (hq : 0<q) (ho : q%2=1)
    (hr : r<q) (hn : r∉series q ell k) : k+1 ≤ (distinct q (series q ell k)).length := by
  induction k with
  | zero =>
    have hm : 0 ∈ distinct q (series q ell 0) := md.mpr ⟨hq,zero_mem _ _ _⟩
    have := List.length_pos_of_mem hm
    omega
  | succ k ih =>
    have hn0 : r∉series q ell k := fun h => hn (monoSeries h)
    have grow := ih hn0
    obtain ⟨b,hb,hnew,hold⟩ := shiftGrowth hq ho hr hn0
    have hnd : (b::distinct q (series q ell k)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hold (md.mp h).2,nd _ _⟩
    have hs : b::distinct q (series q ell k) ⊆ distinct q (series q ell (k+1)) := by
      intro x hx
      rcases List.mem_cons.mp hx with h|h
      · exact h ▸ md.mpr ⟨hb,hnew⟩
      · exact md.mpr ⟨(md.mp h).1,monoSeries (md.mp h).2⟩
    have hL := subLen hnd hs
    simp only [List.length_cons] at hL
    omega

theorem all_coefficients {q ell r : Nat} (hq : 0<q) (ho : q%2=1) (hr : r<q) :
    r ∈ series q ell (q-1) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hlow := smallWhenMissing hq ho hr hn
  have hnd : (r::distinct q (series q ell (q-1))).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hn (md.mp h).2,nd _ _⟩
  have hs : r::distinct q (series q ell (q-1)) ⊆ List.range q := by
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_cons.mp ha with h|h
    · omega
    · exact (md.mp h).1
  have hL := subLen hnd hs
  simp only [List.length_cons,List.length_range] at hL
  omega

#print axioms all_coefficients
end OddUlamCandidate.Linear
