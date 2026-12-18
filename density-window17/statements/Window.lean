import Growth
namespace UlamWindowLean
open UlamGrowth

theorem unique_cut {w : Word} {a b : Nat} (hu : ulam w = true)
    (ha : ValidCut w a) (hb : ValidCut w b) : a = b := by
  rcases ha with ⟨ha0, haL, hane, hau, hav⟩
  rcases hb with ⟨hb0, hbL, hbne, hbu, hbv⟩
  have hl : w.length ≠ 1 := by omega
  let cuts := (List.range (w.length-1)).filter (fun i => evalCut w (i+1))
  have len : cuts.length = 1 := by
    rw [ulam_rule] at hu
    simpa [hl, List.countP_eq_length_filter, cuts] using hu
  have hm (j : Nat) (h0 : 0 < j) (hL : j < w.length)
      (hne : w.take j ≠ w.drop j) (hU : ulam (w.take j) = true)
      (hV : ulam (w.drop j) = true) : w.length-j-1 ∈ cuts := by
    have h1 : w.length-j-1+1 < w.length := by omega
    have h2 : w.length-(w.length-j-1+1) = j := by omega
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [evalCut, h1, h2, hne, hU, hV]⟩
  have ma := hm a ha0 haL hane hau hav
  have mb := hm b hb0 hbL hbne hbu hbv
  cases hs : cuts with
  | nil => simp [hs] at len
  | cons k rest =>
    have hh : rest = [] := by simpa [hs] using len
    rw [hs, hh] at ma mb
    simp at ma mb
    omega


def edge (x : Word) (i j : Nat) := ulam ((x.drop i).take (j-i))
def mark (x p : Word) (i : Nat) := ulam (x.drop i ++ p)

def admissible (x : Word) (f : Nat → Bool) : Prop := ∀ i k l,
  i<k → i<l → k≤x.length → l≤x.length →
  f i=true → f k=true → f l=true → edge x i k=true → edge x i l=true → k=l

theorem start_cut {x p : Word} {i j : Nat} (h : i<j) (hx : j≤x.length)
    (hp : x.length < p.length) (he : edge x i j=true) (hj : mark x p j=true) :
    ValidCut (x.drop i ++ p) (j-i) := by
  have hsize : j-i ≤ (x.drop i).length := by simp; omega
  have ht := List.take_append_of_le_length (l₂:=p) hsize
  have hd : (x.drop i ++ p).drop (j-i) = x.drop j ++ p := by
    rw [List.drop_append_of_le_length hsize, List.drop_drop, show i+(j-i)=j by omega]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · rw [ht,hd]
    intro eq
    have hlen := congrArg List.length eq
    simp only [List.length_take, List.length_drop, List.length_append] at hlen
    omega
  · rw [ht]; exact he
  · rw [hd]; exact hj

theorem marks_admissible (x p : Word) (hp : x.length < p.length) :
    admissible x (mark x p) := by
  intro i k l hik hil hk hl hi hf hg he hd
  have h := unique_cut hi (start_cut hik hk hp he hf) (start_cut hil hl hp hd hg)
  omega

def score : Nat → (Nat → Bool) → Nat
  | 0, f => (f 0).toNat
  | b+1, f => (f 0).toNat + score b (fun i => f (i+1))

def CapacityOK (b : Nat) (c : Word → Nat) : Prop :=
  ∀ x : Word, x.length=b → ∀ f, admissible x f → score b f ≤ c x

def mass : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | n+1, f => mass n (fun w => f (false::w)) + mass n (fun w => f (true::w))

theorem mass_mono (n : Nat) {f g : Word → Nat}
    (h : ∀ w : Word, w.length=n → f w ≤ g w) : mass n f ≤ mass n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply Nat.add_le_add <;> apply ih <;> intro w hw <;> apply h <;> simp [hw]

theorem mass_add (n : Nat) (f g : Word → Nat) :
    mass n (fun w => f w+g w) = mass n f + mass n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [mass]
    rw [ih (fun w => f (false::w)) (fun w => g (false::w)),
      ih (fun w => f (true::w)) (fun w => g (true::w))]
    omega

theorem mass_mul (n a : Nat) (f : Word → Nat) :
    mass n (fun w => a*f w) = a * mass n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [mass]
    rw [ih (fun w => f (false::w)), ih (fun w => f (true::w)), Nat.mul_add]

theorem mass_const (n a : Nat) : mass n (fun _ => a) = 2^n*a := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_two, Nat.mul_add, Nat.add_mul]

theorem mass_split (b m : Nat) (f : Word → Nat) :
    mass (m+b) f = mass b (fun x => mass m (fun p => f (x++p))) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih =>
    change mass (m+b) (fun w => f (false::w)) + mass (m+b) (fun w => f (true::w)) = _
    rw [ih (fun w => f (false::w)), ih (fun w => f (true::w))]
    rfl

def tailScore : Nat → Word → Nat
  | 0, w => (ulam w).toNat
  | b+1, w => (ulam w).toNat + tailScore b w.tail

def count (n : Nat) := mass n (fun w => (ulam w).toNat)
def layers : Nat → Nat → Nat
  | 0, m => count m
  | b+1, m => count (m+(b+1)) + 2 * layers b m

theorem score_tail (b i : Nat) (w : Word) :
    tailScore b (w.drop i) = score b (fun k => ulam (w.drop (i+k))) := by
  induction b generalizing i with
  | zero => simp [score,tailScore]
  | succ b ih =>
    simp only [score,tailScore,List.tail_drop,Nat.add_zero]
    rw [ih (i+1)]
    congr 2
    funext k
    rw [show i+1+k=i+(k+1) by omega]

theorem expected_score (m b : Nat) :
    mass (m+b) (tailScore b) = layers b m := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change mass (m+(b+1)) (fun w => (ulam w).toNat + tailScore b w.tail) = _
    rw [mass_add]
    change count (m+(b+1)) + (mass (m+b) (tailScore b) + mass (m+b) (tailScore b)) = _
    rw [ih]; simp [layers, Nat.two_mul]

theorem score_congr {f g : Nat → Bool} (b : Nat)
    (h : ∀ i, i≤b → f i=g i) : score b f=score b g := by
  induction b generalizing f g with
  | zero => simp [score, h]
  | succ b ih =>
    simp only [score, h 0 (by omega)]
    rw [ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (by intro i hi; exact h _ (by omega))]

theorem score_prefix {x : Word} (p : Word) (b : Nat) (hx : x.length=b) :
    tailScore b (x++p) = score b (mark x p) := by
  have h := score_tail b 0 (x++p)
  simp only [List.drop_zero, Nat.zero_add] at h
  rw [h]
  apply score_congr
  intro i hi
  simp only [mark, List.drop_append_of_le_length (show i ≤ x.length by omega)]

theorem literal_capacity_bound (m b : Nat) (c : Word → Nat) (hmb : b<m)
    (cap : CapacityOK b c) : layers b m ≤ 2^m * mass b c := by
  rw [← expected_score, mass_split, ← mass_mul]
  apply mass_mono
  intro x hx
  rw [← mass_const]
  apply mass_mono
  intro p hp
  rw [score_prefix p b hx]
  exact cap x hx _ (marks_admissible x p (by omega))

def capThree (x : Word) : Nat := if edge x 0 2 then 2 else 3

theorem three_capacity : CapacityOK 2 capThree := by
  intro x hx f ha
  have e1 : edge x 0 1 = true := by
    unfold edge; rw [ulam_rule]; simp [hx, show min 1 2 = 1 by decide]
  have bad (h0 : f 0=true) (h1 : f 1=true) (h2 : f 2=true) (h : edge x 0 2=true) : False := by
    have := ha 0 1 2 (by decide) (by decide) (by omega) (by omega) h0 h1 h2 e1 h
    omega
  change (f 0).toNat+((f 1).toNat+(f 2).toNat) ≤ capThree x
  unfold capThree
  cases he : edge x 0 2 <;> cases e0 : f 0 <;> cases e1' : f 1 <;> cases e2 : f 2
  all_goals first | exact False.elim (bad e0 e1' e2 he) | decide

theorem lit_one (a : Bool) : ulam [a]=true := by rw [ulam_rule]; rfl

theorem lit_two (a b : Bool) : ulam [a,b] = decide (a≠b) := by
  rw [ulam_rule]
  cases a <;> cases b <;> simp [List.range_succ, evalCut, lit_one]

theorem three_block_exact : mass 2 capThree = 10 := by
  simp [mass, capThree, edge, lit_two]

/-- Equals (d_m+d_(m+1)+d_(m+2))/3 ≤ 5/6, cleared of denominators. -/
theorem three_length_bound (m : Nat) (hm : 2<m) :
    count (m+2) + 2*count (m+1) + 4*count m ≤ 10*2^m := by
  have h := literal_capacity_bound m 2 capThree hm three_capacity
  rw [three_block_exact] at h
  simp [layers, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc] at h
  omega

#print axioms marks_admissible
#print axioms literal_capacity_bound
#print axioms three_length_bound

/-- A near-end cut with unequal factors certified by a long central gap. -/
def near (l r n k : Nat) : Prop := (0<k ∧ k≤l) ∨ (n-r≤k ∧ k<n)
instance (l r n k : Nat) : Decidable (near l r n k) := by unfold near; infer_instance

def nearCheck (w : Word) (l r k : Nat) : Bool :=
  decide (near l r w.length k) && ulam (w.take k) && ulam (w.drop k)

/-- No extra "equal halves" cut can slip past the shared-budget test. -/
theorem near_valid {w : Word} {l r gap k : Nat} (hlen : w.length=l+gap+r)
    (hl : l<gap) (hr : r<gap) (ht : nearCheck w l r k=true) : ValidCut w k := by
  simp only [nearCheck, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨hk, ht⟩, hd⟩
  have h0 : 0<k := by rcases hk with h|h <;> omega
  have hL : k<w.length := by rcases hk with h|h <;> omega
  refine ⟨h0,hL,?_,ht,hd⟩
  intro heq
  have ee := congrArg List.length heq
  simp only [List.length_drop,List.length_take] at ee
  rcases hk with h|h <;> omega

private theorem length_le_one_of_pairEq {xs : List Nat} (h : xs.Nodup)
    (eq : ∀ i ∈ xs, ∀ j ∈ xs, i=j) : xs.length≤1 := by
  cases xs with
  | nil => simp
  | cons a q =>
    cases q with
    | nil => simp
    | cons b r =>
      have hab := eq a (by simp) b (by simp)
      subst b
      simp at h

/-- In a word with two collars and a longer separating gap, all marked
    head- and tail-neighbor candidates together spend at most one cut. -/
theorem literal_shared_budget {w : Word} {l r gap : Nat}
    (hlen : w.length=l+gap+r) (hl : l<gap) (hr : r<gap) (hu : ulam w=true) :
    ((List.range (w.length+1)).filter (nearCheck w l r)).length≤1 := by
  apply length_le_one_of_pairEq
  · exact List.filter_sublist.nodup List.nodup_range
  · intro i hi j hj
    exact unique_cut hu (near_valid hlen hl hr (List.mem_filter.mp hi).2)
      (near_valid hlen hl hr (List.mem_filter.mp hj).2)

#print axioms literal_shared_budget

def enum : Nat → List Word
  | 0 => [[]]
  | n+1 => (enum n).map (false::·) ++ (enum n).map (true::·)

theorem enum_mem (n : Nat) (w : Word) : w ∈ enum n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [enum]
  | succ n ih =>
    cases w with
    | nil => simp [enum]
    | cons a w => cases a <;> simp [enum,ih]

theorem enum_nodup (n : Nat) : (enum n).Nodup := by
  induction n with
  | zero => simp [enum]
  | succ n ih =>
    unfold enum
    apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr; exact ih.imp (by intro a b h eq; exact h (List.cons.inj eq).2)
    · apply List.pairwise_map.mpr; exact ih.imp (by intro a b h eq; exact h (List.cons.inj eq).2)
    · intro a ha b hb eq
      rcases List.mem_map.mp ha with ⟨u,_,rfl⟩
      rcases List.mem_map.mp hb with ⟨v,_,rfl⟩
      cases eq

theorem enum_filter (n : Nat) (f : Word → Bool) :
    mass n (fun w=> (f w).toNat) = ((enum n).filter f).length := by
  induction n generalizing f with
  | zero => cases hh : f [] <;> simp [mass, enum, hh]
  | succ n ih =>
    simp only [mass,enum,List.filter_append,List.length_append,List.filter_map,List.length_map]
    rw [ih (fun w=> f (false::w)),ih (fun w=> f (true::w))]
    rfl

theorem count_eq_actual (n : Nat) : count n = ((enum n).filter ulam).length := enum_filter n ulam

#print axioms count_eq_actual
#print axioms enum_nodup
#print axioms enum_mem
end UlamWindowLean

