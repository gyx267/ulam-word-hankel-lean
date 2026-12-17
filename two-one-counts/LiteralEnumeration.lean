import LiteralTwoOne

/-! A literal bijection between length-constrained triples and two-one words. -/
namespace UlamTwoLiteral
open UlamGrowth UlamStructure

abbrev Triple := Nat × Nat × Nat

def total (t : Triple) : Nat := t.1 + t.2.1 + t.2.2
def render (t : Triple) : Word := twoWord t.1 t.2.1 t.2.2

def tuples (n : Nat) : List Triple := (List.range (n+1)).flatMap (fun x =>
  (List.range (n-x+1)).map (fun y => (x,y,n-x-y)))

theorem tuples_mem (n : Nat) (t : Triple) : t ∈ tuples n ↔ total t = n := by
  rcases t with ⟨x,y,z⟩
  simp only [tuples, total, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl, rfl⟩
    omega
  · intro h
    exact ⟨x, by omega, y, by omega, rfl, rfl, by omega⟩

theorem tuples_nodup (n : Nat) : (tuples n).Nodup := by
  unfold tuples List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x hx
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b hab h
    exact hab (congrArg (fun t : Triple => t.2.1) h)
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hab ta hta tb htb he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hta
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp htb
    exact hab (congrArg (fun t : Triple => t.1) he)

theorem no_ones_zeros (w : Word) (h : w.count true = 0) : w = zeros w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      have h' : w.count true = 0 := by simpa using h
      change false :: w = false :: zeros w.length
      rw [←ih h']
    | true =>
      simp at h

theorem one_ones_oneWord (w : Word) (h : w.count true = 1) : ∃ x z, w = oneWord x z := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b with
    | false =>
      have h' : w.count true = 1 := by simpa using h
      obtain ⟨x,z,rfl⟩ := ih h'
      exact ⟨x+1,z,rfl⟩
    | true =>
      have h' : w.count true = 0 := by simp at h; omega
      exact ⟨0,w.length,congrArg (List.cons true) (no_ones_zeros w h')⟩

theorem two_ones_twoWord (w : Word) (h : w.count true = 2) :
    ∃ x y z, w = twoWord x y z := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b with
    | false =>
      have h' : w.count true = 2 := by simpa using h
      obtain ⟨x,y,z,rfl⟩ := ih h'
      exact ⟨x+1,y,z,rfl⟩
    | true =>
      have h' : w.count true = 1 := by simp at h; omega
      obtain ⟨y,z,rfl⟩ := one_ones_oneWord w h'
      exact ⟨0,y,z,rfl⟩

theorem twoWord_weight (x y z : Nat) : (twoWord x y z).count true = 2 := by
  simp [twoWord, zeros, List.count_replicate]

theorem twoWord_cons (x y z : Nat) :
    twoWord x y z = zeros x ++ true :: oneWord y z := by
  simp only [twoWord, oneWord, List.append_assoc, List.cons_append, List.nil_append]

theorem twoWord_eq_iff (x y z a b c : Nat) :
    twoWord x y z = twoWord a b c ↔ x=a ∧ y=b ∧ z=c := by
  constructor
  · intro h
    rw [twoWord_cons, twoWord_cons] at h
    have h₁ := congrArg (fun w : Word => w.idxOf true) h
    simp only [List.idxOf_append, List.idxOf_cons_self] at h₁
    have hh (j : Nat) : true ∉ zeros j := by simp [zeros]
    simp only [hh, if_false, zeros_len, Nat.zero_add] at h₁
    subst a
    have h₂ := (List.cons.inj (List.append_cancel_left h)).2
    exact ⟨rfl,(oneWord_eq_iff _ _ _ _).mp h₂⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem render_inj (a b : Triple) (he : render a = render b) : a=b := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨x',y',z'⟩
  obtain ⟨rfl,rfl,rfl⟩ := (twoWord_eq_iff x y z x' y' z').mp he
  rfl

/-- Repetitions are ruled out before filtering by Ulam membership. -/
theorem literal_weight2_words_spec (n : Nat) :
    ((tuples n).map render).Nodup ∧
      ∀ w : Word, w ∈ (tuples n).map render ↔ w.length=n+2 ∧ w.count true=2 := by
  constructor
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact (tuples_nodup n).imp (fun h he => h (render_inj _ _ he))
  · intro w
    constructor
    · intro hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      have ht := (tuples_mem n a).mp ha
      exact ⟨by unfold render; rw [twoWord_len]; exact congrArg (·+2) ht, twoWord_weight _ _ _⟩
    · rintro ⟨hl,hc⟩
      obtain ⟨x,y,z,rfl⟩ := two_ones_twoWord w hc
      apply List.mem_map.mpr
      refine ⟨(x,y,z), (tuples_mem n _).mpr ?_, rfl⟩
      simp only [twoWord_len] at hl
      show x+y+z=n
      omega

theorem literal_weight2_ulam_spec (n : Nat) :
    (((tuples n).map render).filter ulam).Nodup ∧
      ∀ w : Word, w ∈ ((tuples n).map render).filter ulam ↔
       w.length=n+2 ∧ w.count true=2 ∧ ulam w = true := by
  obtain ⟨hnd,hs⟩ := literal_weight2_words_spec n
  refine ⟨hnd.filter _, ?_⟩
  intro w
  rw [List.mem_filter, hs]
  exact and_assoc

#print axioms literal_weight2_ulam_spec

end UlamTwoLiteral

