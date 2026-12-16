import Lean

namespace ModularRecursion

def substring (w : List Bool) (i len : Nat) : List Bool := (w.drop i).take len

def nonIdentical (w : List Bool) (i len left : Nat) : Bool :=
  if left = len-left then !(substring w i left == substring w (i+left) (len-left)) else true

def slot (rows : Array Nat) (i len : Nat) : Bool := (rows.getD i 0).testBit len

def tableRule (w : List Bool) (rows : Array Nat) (i len : Nat) : Bool :=
  if len = 1 then true else
    ((List.range (len-1)).foldl (fun acc t =>
      let l := t+1
      let b := slot rows i l && slot rows (i+l) (len-l) && nonIdentical w i len l
      acc + if b then 1 else 0) 0) == 1

def recAt (w : List Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, i, len => if len = 1 then true else
    ((List.range (len-1)).foldl (fun acc t =>
      let l := t+1
      let b := recAt w fuel i l && recAt w fuel (i+l) (len-l) && nonIdentical w i len l
      acc + if b then 1 else 0) 0) == 1

theorem foldl_equiv (xs : List Nat) (f g : Nat → Nat → Nat) (acc : Nat)
    (h : ∀ x ∈ xs, ∀ a, f a x = g a x) :
    xs.foldl f acc = xs.foldl g acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) acc]
    apply ih
    intro y hy a
    exact h y (by simp [hy]) a

theorem rule_sound (w : List Bool) (rows : Array Nat)
    (h : ∀ i len, i+len ≤ w.length → 0<len → slot rows i len = tableRule w rows i len)
    (fuel i len : Nat) (hf : len ≤ fuel) (hi : i+len ≤ w.length) (hp : 0<len) :
    slot rows i len = recAt w fuel i len := by
  induction fuel generalizing i len with
  | zero => omega
  | succ fuel ih =>
    rw [h _ _ hi hp, tableRule, recAt]
    by_cases hl : len = 1
    · simp [hl]
    · simp only [if_neg hl]
      apply congrArg (fun x : Nat => x == 1)
      apply foldl_equiv
      intro t ht acc
      have ht' := List.mem_range.mp ht
      rw [ih i (t+1) (by omega) (by omega) (by omega),
          ih (i+(t+1)) (len-(t+1)) (by omega) (by omega) (by omega)]

#print axioms rule_sound


def oneCheckedRow (w : List Bool) (rows : Array Nat) (i : Nat) : Bool :=
  (List.range (w.length-i)).all
    (fun k => slot rows i (k+1) == tableRule w rows i (k+1))

def allCheckedRows (w : List Bool) (rows : Array Nat) : Bool :=
  (List.range w.length).all (oneCheckedRow w rows)

theorem checked_row_sound (w : List Bool) (rows : Array Nat)
    (h : allCheckedRows w rows = true) (i len : Nat) (hi : i+len ≤ w.length)
    (hp : 0<len) : slot rows i len = tableRule w rows i len := by
  have hrow := (List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))
  have hitem := (List.all_eq_true.mp hrow) (len-1) (List.mem_range.mpr (by omega))
  rw [show len - 1 + 1 = len by omega] at hitem
  exact beq_iff_eq.mp hitem

theorem checked_sound (w : List Bool) (rows : Array Nat)
    (h : allCheckedRows w rows = true) (i len : Nat) (hi : i+len ≤ w.length)
    (hp : 0<len) : slot rows i len = recAt w len i len :=
  rule_sound w rows (checked_row_sound w rows h) len i len (by omega) hi hp

def noLongTail (w : List Bool) (rows : Array Nat) : Bool :=
  (List.range w.length).all (fun i =>
    if i=0 then true else
    (List.range 10).all (fun l =>
      if i+l+11 ≤ w.length then !(slot rows i (l+11)) else true))

theorem checked_tail_sound (w : List Bool) (rows : Array Nat)
    (h : allCheckedRows w rows = true) (hs : noLongTail w rows = true)
    {i len : Nat} (hi : 0<i) (hl : 11≤len) (hu : len≤20) (hsize : i+len ≤ w.length) :
    recAt w len i len = false := by
  have hrow := (List.all_eq_true.mp hs) i (List.mem_range.mpr (by omega))
  simp only [if_neg (show i ≠ 0 by omega)] at hrow
  have hitem := (List.all_eq_true.mp hrow) (len-11) (List.mem_range.mpr (by omega))
  rw [show len-11+11 = len by omega, if_pos (show i+(len-11)+11 ≤ w.length by omega), checked_sound w rows h i len hsize (by omega)] at hitem
  simpa using hitem

#print axioms checked_sound
#print axioms checked_tail_sound


theorem rec_fuels (w : List Bool) (len : Nat) :
    ∀ i f g, len ≤ f → len ≤ g → recAt w f i len = recAt w g i len := by
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro i f g hf hg
    cases f with
    | zero =>
      have hz : len = 0 := by omega
      subst len
      cases g <;> simp [recAt]
    | succ f =>
      cases g with
      | zero =>
        have hz : len = 0 := by omega
        subst len
        simp [recAt]
      | succ g =>
        by_cases h : len = 1
        · simp [recAt, h]
        · simp only [recAt, if_neg h]
          apply congrArg (fun x : Nat => x == 1)
          apply foldl_equiv
          intro t ht acc
          have ht' := List.mem_range.mp ht
          rw [ih (t+1) (by omega) i f g (by omega) (by omega),
              ih (len-(t+1)) (by omega) (i+(t+1)) f g (by omega) (by omega)]

theorem sub_nested (w : List Bool) (i len start size : Nat) (h : start+size ≤ len) :
    substring (substring w i len) start size = substring w (i+start) size := by
  unfold substring
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

theorem sub_congr (w v : List Bool) (i j len start size : Nat)
    (h : substring w i len = substring v j len) (hsize : start+size ≤ len) :
    substring w (i+start) size = substring v (j+start) size := by
  have hg := congrArg (fun a => substring a start size) h
  simpa only [sub_nested _ _ _ _ _ hsize] using hg

theorem rec_span (w v : List Bool) (fuel i j len : Nat)
    (h : substring w i len = substring v j len) :
    recAt w fuel i len = recAt v fuel j len := by
  induction fuel generalizing i j len with
  | zero => rfl
  | succ fuel ih =>
    by_cases he : len = 1
    · simp [recAt, he]
    · simp only [recAt, if_neg he]
      apply congrArg (fun x : Nat => x == 1)
      apply foldl_equiv
      intro t ht acc
      have ht' := List.mem_range.mp ht
      have hl := sub_congr w v i j len 0 (t+1) h (by omega)
      simp only [Nat.add_zero] at hl
      have hr := sub_congr w v i j len (t+1) (len-(t+1)) h (by omega)
      rw [ih i j (t+1) hl, ih _ _ _ hr]
      unfold nonIdentical
      rw [hl, hr]

#print axioms rec_fuels
#print axioms rec_span


def Safe (w : List Bool) : Prop :=
  ∀ i k : Nat, 0<i → 11≤k → k≤20 → i+k≤w.length → recAt w k i k = false

theorem foldl_keep (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a _ => a) acc = acc := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem safe_long (w : List Bool) (hs : Safe w) (k : Nat) :
    ∀ i, 0<i → 11≤k → i+k≤w.length → recAt w k i k = false := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi hk hsize
    by_cases h20 : k ≤ 20
    · exact hs i k hi hk h20 hsize
    · obtain ⟨f, rfl⟩ : ∃ f : Nat, k = f+1 := ⟨k-1, by omega⟩
      have hcut (t : Nat) (ht : t ∈ List.range (f+1-1)) :
          (recAt w f i (t+1) && recAt w f (i+(t+1)) (f+1-(t+1)) &&
           nonIdentical w i (f+1) (t+1)) = false := by
        have ht' := List.mem_range.mp ht
        by_cases hl : 11 ≤ t+1
        · have hfalse := ih (t+1) (by omega) i hi hl (by omega)
          rw [rec_fuels w (t+1) i f (t+1) (by omega) (by omega), hfalse]
          rfl
        · have hfalse := ih (f+1-(t+1)) (by omega) (i+(t+1)) (by omega) (by omega) (by omega)
          rw [rec_fuels w (f+1-(t+1)) (i+(t+1)) f (f+1-(t+1)) (by omega) (by omega), hfalse]
          simp
      rw [recAt, if_neg (show f+1 ≠ 1 by omega)]
      have hz := foldl_equiv (List.range (f+1-1))
        (fun acc t => acc + if recAt w f i (t+1) && recAt w f (i+(t+1)) (f+1-(t+1))
                   && nonIdentical w i (f+1) (t+1) then 1 else 0)
        (fun acc _ => acc) 0 (fun t ht acc => by dsimp only; rw [hcut t ht]; rfl)
      rw [hz, foldl_keep]
      rfl

#print axioms safe_long


theorem sub_append_old (w : List Bool) (b : Bool) (i k : Nat)
    (h : i+k ≤ w.length) : substring (w++[b]) i k = substring w i k := by
  unfold substring
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

def ending19 (w : List Bool) : List Bool := w.drop (w.length-19)

theorem span20_append (w : List Bool) (b : Bool) (hw : 20≤w.length) :
    substring (w++[b]) (w.length-19) 20 = ending19 w ++ [b] := by
  unfold substring ending19
  rw [List.drop_append_of_le_length (by omega)]
  have he : ((List.drop (w.length-19) w) ++ [b]).length = 20 := by
    simp only [List.length_append, List.length_drop, List.length_singleton]
    omega
  rw [← he, List.take_length]

theorem suffix_append (w v : List Bool) (b : Bool) (k : Nat)
    (hw : 20≤w.length) (hv : 20≤v.length) (hk : k≤20) (he : ending19 w = ending19 v) :
    substring (w++[b]) (w.length+1-k) k = substring (v++[b]) (v.length+1-k) k := by
  have hh : substring (w++[b]) (w.length-19) 20 = substring (v++[b]) (v.length-19) 20 := by
    rw [span20_append w b hw, span20_append v b hv, he]
  have hh' := sub_congr _ _ _ _ _ (20-k) k hh (by omega)
  rw [show w.length-19+(20-k)=w.length+1-k by omega,
      show v.length-19+(20-k)=v.length+1-k by omega] at hh'
  exact hh'

theorem safe_append_transfer (w v : List Bool) (b : Bool)
    (hw : 20≤w.length) (hv : 20≤v.length) (he : ending19 w = ending19 v)
    (hs : Safe w) (hsv : Safe (v++[b])) : Safe (w++[b]) := by
  intro i k hi hl hu hsize
  by_cases h : i+k ≤ w.length
  · rw [rec_span (w++[b]) w k i i k (sub_append_old w b i k h)]
    exact hs i k hi hl hu h
  · have hsize' : i+k ≤ w.length+1 := by simpa using hsize
    have hi' : i=w.length+1-k := by omega
    subst i
    rw [rec_span (w++[b]) (v++[b]) k (w.length+1-k) (v.length+1-k) k
       (suffix_append w v b k hw hv hu he)]
    exact hsv (v.length+1-k) k (by omega) hl hu (by simp; omega)

#print axioms suffix_append
#print axioms safe_append_transfer


def prefixBit (w : List Bool) (j : Nat) : Bool :=
  recAt w (w.length-j) 0 (w.length-j)

theorem range_shift (a n : Nat) :
    List.range' a n = (List.range n).map (fun t => a+t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.range_succ, List.map_append, ih]
    simp

def shortBit (w : List Bool) (b : Bool) (t : Nat) : Bool :=
  prefixBit w (9-t) &&
  recAt (w++[b]) (10-t) (w.length+1-(10-t)) (10-t)

theorem short_rule (w : List Bool) (b : Bool)
    (hw : 20≤w.length) (hs : Safe (w++[b])) :
    recAt (w++[b]) (w.length+1) 0 (w.length+1) =
    (((List.range 10).foldl (fun a t => a + if shortBit w b t then 1 else 0) 0) == 1) := by
  let n := w.length
  let f (a t : Nat) : Nat :=
    a + if recAt (w++[b]) n 0 (t+1) &&
           recAt (w++[b]) n (t+1) (n+1-(t+1)) &&
           nonIdentical (w++[b]) 0 (n+1) (t+1) then 1 else 0
  rw [recAt, if_neg (show w.length+1 ≠ 1 by omega)]
  simp only [Nat.zero_add, Nat.add_sub_cancel]
  change (List.foldl f 0 (List.range n) == 1) = _
  have hsplit : List.range n = List.range (n-10) ++ List.range' (n-10) 10 := by
    simp only [List.range_eq_range']
    have hk := @List.range'_append_1 0 (n-10) 10
    simpa only [Nat.zero_add, show n-10+10=n by omega] using hk.symm
  rw [hsplit, List.foldl_append]
  have hz := foldl_equiv (List.range (n-10)) f (fun x _ => x) 0 (by
    intro t ht a
    have htr := List.mem_range.mp ht
    have hfalse := safe_long (w++[b]) hs (n+1-(t+1)) (t+1)
      (by omega) (by omega) (by simp [n]; omega)
    have hfu := rec_fuels (w++[b]) (n+1-(t+1)) (t+1) n (n+1-(t+1))
      (by omega) (by omega)
    simp only [f, hfu, hfalse, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      if_false, Nat.add_zero])
  rw [hz, foldl_keep, range_shift, List.foldl_map]
  apply congrArg (fun a : Nat => a == 1)
  apply foldl_equiv
  intro t ht a
  have htr := List.mem_range.mp ht
  have hn : n=w.length := rfl
  have hleft : n-10+t+1=w.length-(9-t) := by omega
  have hright : n+1-(n-10+t+1)=10-t := by omega
  have hright' : n-10+t+1=w.length+1-(10-t) := by omega
  have hpold := sub_append_old w b 0 (w.length-(9-t)) (by omega)
  have hp := rec_span (w++[b]) w n 0 0 (w.length-(9-t)) hpold
  have hpf := rec_fuels w (w.length-(9-t)) 0 n (w.length-(9-t)) (by omega) (by omega)
  have hrf := rec_fuels (w++[b]) (10-t) (w.length+1-(10-t)) n (10-t) (by omega) (by omega)
  simp only [f, shortBit, prefixBit]
  have hL : recAt (w++[b]) n 0 (n-10+t+1) = recAt w (w.length-(9-t)) 0 (w.length-(9-t)) := by rwa [hleft, hp]
  have hR : recAt (w++[b]) n (n-10+t+1) (n+1-(n-10+t+1)) =
      recAt (w++[b]) (10-t) (w.length+1-(10-t)) (10-t) := by
    rw [hright, hright', hrf]
  rw [hL,hR]
  unfold nonIdentical
  simp only [Nat.zero_add, if_neg (show n-10+t+1 ≠ n+1-(n-10+t+1) by omega),
    Bool.and_true]

def memoryState (w : List Bool) : List Bool × List Bool :=
  (ending19 w, (List.range 10).map (prefixBit w))

def stateFromTable (w : List Bool) (rows : Array Nat) : List Bool × List Bool :=
  (ending19 w, (List.range 10).map (fun j => slot rows 0 (w.length-j)))

theorem table_state_sound (w : List Bool) (rows : Array Nat)
    (hc : allCheckedRows w rows = true) (hw : 20≤w.length) :
    stateFromTable w rows = memoryState w := by
  unfold stateFromTable memoryState
  apply congrArg (Prod.mk (ending19 w))
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  exact checked_sound w rows hc _ _ (by omega) (by omega)

#print axioms short_rule
#print axioms table_state_sound


theorem ending_append (w : List Bool) (b : Bool) (hw : 20≤w.length) :
    ending19 (w++[b]) = List.drop 1 (ending19 w ++ [b]) := by
  unfold ending19
  rw [← List.drop_append_of_le_length (show w.length-19 ≤ w.length by omega), List.drop_drop]
  have hi : (w++[b]).length-19 = w.length-19+1 := by simp; omega
  rw [hi]

theorem prefix_shift (w : List Bool) (b : Bool) (i : Nat) (hi : 0<i) :
    prefixBit (w++[b]) i = prefixBit w (i-1) := by
  unfold prefixBit
  have he : (w++[b]).length-i = w.length-(i-1) := by simp; omega
  rw [he]
  exact rec_span _ _ _ _ _ _ (sub_append_old w b 0 (w.length-(i-1)) (by omega))

theorem transfer_one (w v : List Bool) (b : Bool)
    (hw : 20≤w.length) (hv : 20≤v.length) (hs : Safe w)
    (hm : memoryState w = memoryState v) (hsv : Safe (v++[b])) :
    Safe (w++[b]) ∧ memoryState (w++[b]) = memoryState (v++[b]) := by
  have he : ending19 w = ending19 v := congrArg Prod.fst hm
  have hsig : (List.range 10).map (prefixBit w) = (List.range 10).map (prefixBit v) :=
    congrArg Prod.snd hm
  have hbits := List.map_inj_left.mp hsig
  have hsw := safe_append_transfer w v b hw hv he hs hsv
  refine ⟨hsw, ?_⟩
  have hnew : prefixBit (w++[b]) 0 = prefixBit (v++[b]) 0 := by
    unfold prefixBit
    simp only [Nat.sub_zero,List.length_append,List.length_singleton]
    rw [short_rule w b hw hsw, short_rule v b hv hsv]
    apply congrArg (fun x : Nat => x == 1)
    apply foldl_equiv
    intro t ht a
    have hk := List.mem_range.mp ht
    have hb := hbits (9-t) (List.mem_range.mpr (by omega))
    have hr := rec_span (w++[b]) (v++[b]) (10-t) (w.length+1-(10-t))
      (v.length+1-(10-t)) (10-t) (suffix_append w v b (10-t) hw hv (by omega) he)
    simp only [shortBit, hb, hr]
  unfold memoryState
  rw [ending_append w b hw,ending_append v b hv,he]
  apply congrArg (Prod.mk (List.drop 1 (ending19 v ++ [b])))
  apply List.map_congr_left
  intro i hi
  by_cases h : i=0
  · rwa [h]
  rw [prefix_shift w b i (by omega), prefix_shift v b i (by omega)]
  apply hbits
  exact List.mem_range.mpr (by have hi' := List.mem_range.mp hi; omega)

theorem safe_prefix (w t : List Bool) (h : Safe (w++t)) : Safe w := by
  intro i k hi hk hl hsize
  have hsub : substring (w++t) i k = substring w i k := by
    unfold substring
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    rw [List.length_drop]; omega
  rw [← rec_span (w++t) w k i i k hsub]
  exact h i k hi hk hl (by simp; omega)

theorem transfer_append (w v t : List Bool) (hw : 20≤w.length) (hv : 20≤v.length)
    (hs : Safe w) (hm : memoryState w = memoryState v) (hsv : Safe (v++t)) :
    Safe (w++t) ∧ memoryState (w++t) = memoryState (v++t) := by
  induction t generalizing w v with
  | nil => simpa using And.intro hs hm
  | cons b t ih =>
    have hsv' : Safe ((v++[b])++t) := by simpa using hsv
    have hd := transfer_one w v b hw hv hs hm (safe_prefix _ _ hsv')
    have h := ih (w++[b]) (v++[b]) (by simp; omega) (by simp; omega)
      hd.1 hd.2 hsv'
    simpa using h

theorem transfer_accept (w v t : List Bool) (hw : 20≤w.length) (hv : 20≤v.length)
    (hs : Safe w) (hm : memoryState w = memoryState v) (hsv : Safe (v++t))
    (hacc : prefixBit (v++t) 0 = true) :
    Safe (w++t) ∧ prefixBit (w++t) 0 = true := by
  obtain ⟨hS,hM⟩ := transfer_append w v t hw hv hs hm hsv
  refine ⟨hS, ?_⟩
  have hsig : (List.range 10).map (prefixBit (w++t)) = (List.range 10).map (prefixBit (v++t)) :=
    congrArg Prod.snd hM
  rw [List.map_inj_left.mp hsig 0 (by decide), hacc]

#print axioms transfer_one
#print axioms transfer_append
#print axioms transfer_accept

end ModularRecursion

