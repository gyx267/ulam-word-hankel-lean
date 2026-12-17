import LiteralEnumeration
import RawHalving

/-! An exact finite partition of raw cut triples into their eight parity cases. -/
namespace UlamTwoLiteral

abbrev Low := Bool × Bool × Bool

def low (t : Triple) : Low :=
  (decide (t.1%2=1), decide (t.2.1%2=1), decide (t.2.2%2=1))

def halve (t : Triple) : Triple := (t.1/2,t.2.1/2,t.2.2/2)

def lift (b : Low) (t : Triple) : Triple :=
  (2*t.1+b.1.toNat,2*t.2.1+b.2.1.toNat,2*t.2.2+b.2.2.toNat)

def weight (b : Low) : Nat := b.1.toNat+b.2.1.toNat+b.2.2.toNat

theorem lift_low (b : Low) (t : Triple) : low (lift b t)=b := by
  rcases b with ⟨i,j,k⟩
  rcases t with ⟨x,y,z⟩
  cases i <;> cases j <;> cases k <;> simp [low, lift, Bool.toNat] <;> omega

theorem lift_halve (b : Low) (t : Triple) : halve (lift b t)=t := by
  rcases b with ⟨i,j,k⟩
  rcases t with ⟨x,y,z⟩
  cases i <;> cases j <;> cases k <;> simp [halve, lift, Bool.toNat] <;> omega

theorem lift_restore (t : Triple) : lift (low t) (halve t)=t := by
  rcases t with ⟨x,y,z⟩
  have h (u : Nat) : 2*(u/2)+(decide (u%2=1)).toNat=u := by
    by_cases hu : u%2=1 <;> simp [hu, Bool.toNat] <;> omega
  simp [lift, low, halve, h]

theorem lift_total (b : Low) (t : Triple) : total (lift b t)=2*total t+weight b := by
  unfold total lift weight
  dsimp
  omega

def good (n w : Nat) : Prop := w≤n ∧ (n-w)%2=0
instance (n w : Nat) : Decidable (good n w) := inferInstanceAs (Decidable (_ ∧ _))

def block (n : Nat) (b : Low) : List Triple :=
  if good n (weight b) then (tuples ((n-weight b)/2)).map (lift b) else []

theorem block_mem (n : Nat) (b : Low) (t : Triple) :
    t ∈ block n b ↔ total t=n ∧ low t=b := by
  unfold block
  constructor
  · split <;> rename_i h
    · intro hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      have hm := (tuples_mem _ _).mp hu
      unfold good at h
      rw [lift_low, lift_total, hm]
      exact ⟨by omega,rfl⟩
    · simp
  · rintro ⟨ht,hl⟩
    have hd := congrArg total (lift_restore t)
    rw [lift_total, ht, hl] at hd
    have hg : good n (weight b) := by unfold good; omega
    rw [if_pos hg]
    exact List.mem_map.mpr ⟨halve t,(tuples_mem _ _).mpr (by omega), by rw [← hl,lift_restore]⟩

theorem block_nodup (n : Nat) (b : Low) : (block n b).Nodup := by
  unfold block
  split
  · rw [List.Nodup, List.pairwise_map]
    apply (tuples_nodup _).imp
    intro u v huv h
    have he := congrArg halve h
    rw [lift_halve, lift_halve] at he
    exact huv he
  · simp

def bitCases : List Low :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem bitCases_all (b : Low) : b∈bitCases := by
  rcases b with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

theorem bitCases_nodup : bitCases.Nodup := by decide

def partition (n : Nat) : List Triple := bitCases.flatMap (block n)

theorem partition_mem (n : Nat) (t : Triple) : t ∈ partition n ↔ total t = n := by
  unfold partition
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b,_,hb⟩
    exact ((block_mem _ _ _).mp hb).1
  · intro ht
    exact ⟨low t, bitCases_all _, (block_mem _ _ _).mpr ⟨ht,rfl⟩⟩

theorem partition_nodup (n : Nat) : (partition n).Nodup := by
  unfold partition List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ => block_nodup n b, bitCases_nodup.imp ?_⟩
  intro a b hab t ht u hu he
  subst u
  exact hab (((block_mem _ _ _).mp ht).2.symm.trans ((block_mem _ _ _).mp hu).2)

theorem nodup_count [DecidableEq α] (a : α) (l : List α) (hl : l.Nodup) :
    l.count a = if a∈l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ⟨hna,hnd⟩ := List.pairwise_cons.mp hl
    by_cases he : a=b
    · subst a
      have hn : b∉l := fun h => hna b h rfl
      simp [ih hnd, hn]
    · simp [List.count_cons_of_ne (Ne.symm he), he, ih hnd]

theorem partition_perm (n : Nat) : (tuples n).Perm (partition n) := by
  apply List.perm_iff_count.mpr
  intro t
  rw [nodup_count _ _ (tuples_nodup _), nodup_count _ _ (partition_nodup _)]
  simp only [tuples_mem, partition_mem]

def event (n : Nat) (p : Nat→Nat→Bool) : Nat :=
  (tuples n).countP (fun t => p (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2))

def eventPrev (n : Nat) (p : Nat→Nat→Bool) : Nat := if n=0 then 0 else event (n-1) p

def transform (b : Low) (c d : Nat) : Nat×Nat :=
  let u := (if !b.1 then c else 0) + (if !b.2.2 then c else 0)
  let v := (if !b.1 then d else 0) + (if !b.2.2 then d else 0)
  let w := c + (if !(b.1 || b.2.2) then d else 0)
  if b.2.1 then (u,w) else (w,v)

theorem transformed_raw (b : Low) (t : Triple) :
    let s := lift b t
    (rawInner s.1 s.2.1 s.2.2,rawPrev s.1 s.2.1 s.2.2) =
       transform b (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2) := by
  rcases b with ⟨i,j,k⟩
  rcases t with ⟨x,y,z⟩
  cases j with
  | false =>
    change (rawInner (2*x+i.toNat) (2*y) (2*z+k.toNat),
      rawPrev (2*x+i.toNat) (2*y) (2*z+k.toNat)) = _
    rw [raw_halve_even, rawPrev_halve_even]
    rfl
  | true =>
    change (rawInner (2*x+i.toNat) (2*y+1) (2*z+k.toNat),
      rawPrev (2*x+i.toNat) (2*y+1) (2*z+k.toNat)) = _
    rw [raw_halve_odd, rawPrev_halve_odd]
    rfl

theorem block_event (n : Nat) (b : Low) (p : Nat→Nat→Bool) :
    (block n b).countP (fun t => p (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2)) =
      if good n (weight b) then event ((n-weight b)/2) (fun c d =>
        p (transform b c d).1 (transform b c d).2) else 0 := by
  unfold block
  split
  · rw [List.countP_map]
    apply List.countP_congr
    intro t _
    have ht := transformed_raw b t
    change p _ _ = true ↔ p _ _ = true
    rw [show rawInner (lift b t).1 (lift b t).2.1 (lift b t).2.2 =
        (transform b (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2)).1 from congrArg Prod.fst ht,
      show rawPrev (lift b t).1 (lift b t).2.1 (lift b t).2.2 =
        (transform b (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2)).2 from congrArg Prod.snd ht]
  · simp

theorem event_assembly (n : Nat) (p : Nat→Nat→Bool) :
    event n p = (bitCases.map (fun b =>
      if good n (weight b) then event ((n-weight b)/2) (fun c d =>
        p (transform b c d).1 (transform b c d).2) else 0)).sum := by
  have h := (partition_perm n).countP_eq
    (fun t => p (rawInner t.1 t.2.1 t.2.2) (rawPrev t.1 t.2.1 t.2.2))
  change event n p = (partition n).countP _ at h
  rw [partition, List.countP_flatMap] at h
  simpa only [Function.comp_def, block_event] using h

theorem event_even (j : Nat) (p : Nat→Nat→Bool) :
    event (2*j) p =
      event j (fun c d => p (c+d) (2*d)) +
      2*eventPrev j (fun c _ => p c c) +
      eventPrev j (fun c _ => p c 0) := by
  have h₀ : good (2*j) 0 := by unfold good; omega
  have h₁ : ¬good (2*j) 1 := by unfold good; omega
  have h₂ : good (2*j) 2 ↔ j≠0 := by unfold good; omega
  have h₃ : ¬good (2*j) 3 := by unfold good; omega
  have h := event_assembly (2*j) p
  simp only [bitCases, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero] at h
  change event (2*j) p = _ at h
  simp only [h₀, h₁, h₂, h₃, if_true, if_false, Nat.sub_zero,
    show 2*j/2=j by omega, show (2*j-2)/2=j-1 by omega,
    transform, Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
    Bool.false_eq_true, if_true, if_false, Nat.zero_add, Nat.add_zero] at h
  simp only [Nat.two_mul] at h ⊢
  by_cases hz : j=0 <;> simp [eventPrev, hz] at h ⊢ <;> omega

theorem event_odd (j : Nat) (p : Nat→Nat→Bool) :
    event (2*j+1) p =
      2*event j p + event j (fun c d => p (2*c) (c+d)) +
      eventPrev j (fun c _ => p 0 c) := by
  have h₀ : ¬good (2*j+1) 0 := by unfold good; omega
  have h₁ : good (2*j+1) 1 := by unfold good; omega
  have h₂ : ¬good (2*j+1) 2 := by unfold good; omega
  have h₃ : good (2*j+1) 3 ↔ j≠0 := by unfold good; omega
  have h := event_assembly (2*j+1) p
  simp only [bitCases, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero] at h
  change event (2*j+1) p = _ at h
  simp only [h₀, h₁, h₂, h₃, if_true, if_false, Nat.sub_zero,
    show (2*j+1-1)/2=j by omega, show (2*j+1-3)/2=j-1 by omega,
    transform, Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
    Bool.false_eq_true, if_true, if_false, Nat.zero_add, Nat.add_zero] at h
  simp only [Nat.two_mul] at h ⊢
  change event (j+j+1) p = event j (fun c d => p c d)+event j (fun c d => p c d)+
    event j (fun c d => p (c+c) (c+d))+eventPrev j (fun c _ => p 0 c)
  by_cases hz : j=0 <;> simp [eventPrev, hz] at h ⊢ <;> omega

#print axioms event_even
#print axioms event_odd

end UlamTwoLiteral

