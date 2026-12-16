import Std

namespace UlamGrowth
abbrev Word := List Bool

def ulam (w : Word) : Bool :=
  if w.length = 1 then true else
  ((List.range (w.length - 1)).filter (fun k =>
    if h : k+1 < w.length then
      let j := w.length-(k+1)
      let a := w.take j
      let b := w.drop j
      decide (a ≠ b) && ulam a && ulam b
    else false)).length == 1
termination_by w.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop]
    omega

def evalCut (w : Word) (l : Nat) : Bool :=
  if l < w.length then
    let j := w.length-l
    decide (w.take j ≠ w.drop j) && ulam (w.take j) && ulam (w.drop j)
  else false

theorem ulam_rule (w : Word) : ulam w =
    if w.length = 1 then true
    else ((List.range (w.length-1)).countP (fun k => evalCut w (k+1))) == 1 := by
  rw [ulam]
  simp only [evalCut,List.countP_eq_length_filter,dite_eq_ite]

def ValidCut (w : Word) (j : Nat) : Prop :=
  0 < j ∧ j < w.length ∧ w.take j ≠ w.drop j ∧
    ulam (w.take j) = true ∧ ulam (w.drop j) = true

def Safe (k : Nat) (w : Word) : Prop :=
  ∀ i j : Nat, 0 < i → i + j ≤ w.length → k ≤ j →
    ulam ((w.drop i).take j) = false

def SafeCheck (k : Nat) (w : Word) : Prop :=
  ∀ i j : Nat, 0 < i → i + j ≤ w.length → k ≤ j → j ≤ 2*k-2 →
    ulam ((w.drop i).take j) = false

@[ext] structure State where
  suffix : Word
  flags : List Bool
deriving DecidableEq, Repr

def state (k : Nat) (w : Word) : State :=
  ⟨w.drop (w.length - (2*k-3)),
    (List.range (k-1)).map (fun i => ulam (w.take (w.length-(k-2)+i)))⟩

def stepWith (ul : Word → Bool) (k : Nat) (s : State) (bit : Bool) : Option State :=
  let x := s.suffix ++ [bit]
  let last := fun j => x.drop (x.length-j)
  let forbidden := (List.range (k-1)).any (fun i => ul (last (k+i)))
  let validCount := (List.range (k-1)).countP (fun i =>
    s.flags[k-2-i]! && ul (last (i+1)))
  if forbidden then none
  else some ⟨x.drop 1, s.flags.drop 1 ++ [validCount == 1]⟩

def step := stepWith ulam

def follow (k : Nat) : State → Word → Option State
  | s, [] => some s
  | s, b :: bs => (step k s b).bind (fun s' => follow k s' bs)

def seed : Word := "110110010110100110010".toList.map (· == '1')
def blockA : Word := "110100110010".toList.map (· == '1')
def blockB : Word := "11010010110100110010110100110010".toList.map (· == '1')

def words : Nat → List Word
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def countUlam (n : Nat) : Nat := ((words n).filter ulam).length

-- Arithmetic completion of the residue-padding part.
theorem padSemigroup (q : Nat) (hq : 14 ≤ q) :
    ∃ a b : Nat, q = 3*a + 8*b := by
  by_cases h0 : q % 3 = 0
  · exact ⟨q / 3, 0, by omega⟩
  by_cases h1 : q % 3 = 1
  · exact ⟨(q-16)/3, 2, by omega⟩
  exact ⟨(q-8)/3, 1, by omega⟩

theorem paddingResidues (n : Nat) (hn : 20099 ≤ n) :
    ∃ (d t a b : Nat), d < 4 ∧
      n = 33 + 20000*t + 12*a + 32*b + ([0,1,14,11] : List Nat)[d]! ∧
      n - 20099 ≤ 20000*t := by
  let d := (n-33)%4
  have hd : d < 4 := by omega
  let e := ([0,1,14,11] : List Nat)[d]!
  have he : e ≤ 14 ∧ e % 4 = d := by
    have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [e,h]
  let p := (n-33-e)/4
  let q := 14+(p-14)%5000
  let t := (p-14)/5000
  have hq : 14 ≤ q := by omega
  obtain ⟨a,b,hab⟩ := padSemigroup q hq
  have hp : 4*p + 33 + e = n := by
    have hd' : d = (n-33)%4 := rfl
    dsimp only [p]
    omega
  have hqMax : q ≤ 5013 := by
    dsimp only [q]
    omega
  have hptq : p = 5000*t + q := by
    dsimp only [t,q]
    omega
  refine ⟨d,t,a,b,hd,?_,?_⟩
  · change n = 33 + 20000*t + 12*a + 32*b + e
    omega
  · omega

theorem ulam_split {w : Word} (hw : 1 < w.length) (hu : ulam w = true) :
    ∃ j, ValidCut w j := by
  rw [ulam_rule] at hu
  simp only [if_neg (by omega : w.length ≠ 1), beq_iff_eq, List.countP_eq_length_filter] at hu
  generalize he : (List.range (w.length-1)).filter (fun k => evalCut w (k+1)) = l at hu
  cases l with
  | nil => simp at hu
  | cons k ks =>
    have hm : k ∈ (List.range (w.length-1)).filter (fun i => evalCut w (i+1)) := by rw [he]; simp
    have hk := List.mem_range.mp (List.mem_filter.mp hm).1
    have hb := (List.mem_filter.mp hm).2
    simp only [evalCut,if_pos (by omega : k+1 < w.length),Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨w.length-(k+1), by omega, by omega, hb.1.1, hb.1.2, hb.2⟩

theorem safeCheck_safe {k : Nat} (hk : 2 ≤ k) (w : Word)
    (h : SafeCheck k w) : Safe k w := by
  intro i j
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    intro hi hij hj
    by_cases hsmall : j ≤ 2*k-2
    · exact h i j hi hij hj hsmall
    let v := (w.drop i).take j
    have hvlen : v.length = j := by
      simp only [v,List.length_take,List.length_drop]
      omega
    cases huv : ulam v with
    | false => rfl
    | true =>
      obtain ⟨t,htp,htl,_,ha,hb⟩ := ulam_split (w:=v) (by omega) huv
      have htl' : t < j := by omega
      by_cases ht : k ≤ t
      · have hc := ih t htl' i hi (by omega) ht
        have hv : v.take t = (w.drop i).take t := by
          simp only [v,List.take_take, Nat.min_eq_left (by omega : t ≤ j)]
        rw [hv,hc] at ha
        contradiction
      · have hc := ih (j-t) (by omega) (i+t) (by omega) (by omega) (by omega)
        have hv : v.drop t = (w.drop (i+t)).take (j-t) := by
          simp only [v,List.drop_take,List.drop_drop,Nat.add_comm]
        rw [hv,hc] at hb
        contradiction

theorem evalCut_small {k : Nat} {w : Word} (hw : 2*k-1 ≤ w.length)
    {l : Nat} (hl₀ : 0 < l) (hl : l < k) :
    evalCut w l = (ulam (w.take (w.length-l)) && ulam (w.drop (w.length-l))) := by
  have hneq : w.take (w.length-l) ≠ w.drop (w.length-l) := by
    intro he
    have hs := congrArg List.length he
    simp only [List.length_take,List.length_drop] at hs
    omega
  simp [evalCut,hneq,if_pos (by omega : l < w.length)]

theorem evalCut_large {k : Nat} {w : Word} (h : Safe k w) {l : Nat}
    (hk : k ≤ l) (hl : l < w.length) : evalCut w l = false := by
  have hs := h (w.length-l) l (by omega) (by omega) hk
  have ht : (w.drop (w.length-l)).take l = w.drop (w.length-l) := by
    apply List.take_of_length_le
    simp only [List.length_drop]
    omega
  rw [ht] at hs
  simp [evalCut,hl,hs]

theorem shortRule {k : Nat} (hk : 2 ≤ k) {w : Word} (hw : 2*k-1 ≤ w.length)
    (hs : Safe k w) :
    ulam w = ((List.countP (fun j =>
      ulam (w.take (w.length-(j+1))) && ulam (w.drop (w.length-(j+1)))) (List.range (k-1))) == 1) := by
  rw [ulam_rule,if_neg (by omega : w.length ≠ 1)]
  apply congrArg (fun z : Nat => z == 1)
  rw [show w.length-1 = (k-1)+(w.length-k) by omega,
    List.range_add, List.countP_append]
  have hz : ((List.range (w.length-k)).map ((k-1)+·)).countP
      (fun j => evalCut w (j+1)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have hi' := List.mem_range.mp hi
    simp [evalCut_large hs (by omega : k ≤ k-1+i+1) (by omega : k-1+i+1 < w.length)]
  rw [hz, Nat.add_zero]
  apply List.countP_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [evalCut_small hw (by omega) (by omega)]

def ending (w : Word) (j : Nat) : Word := w.drop (w.length-j)
def slice (w : Word) (i j : Nat) : Word := (w.drop i).take j

theorem end_append (w : Word) (b : Bool) {j : Nat} (hj : 0 < j) :
    ending (w ++ [b]) j = ending w (j-1) ++ [b] := by
  simp only [ending,List.length_append,List.length_singleton]
  rw [show w.length+1-j = w.length-(j-1) by omega, List.drop_append_of_le_length (by omega)]

theorem end_end (w : Word) {j l : Nat} (h : j ≤ l) :
    ending (ending w l) j = ending w j := by
  simp only [ending,List.length_drop,List.drop_drop]
  congr 1
  omega

theorem slice_old (w : Word) (b : Bool) {i j : Nat} (h : i+j ≤ w.length) :
    slice (w++[b]) i j = slice w i j := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length]
  simp [List.length_drop]; omega

theorem slice_end (w : Word) {i j : Nat} (h : i+j = w.length) :
    slice w i j = ending w j := by
  unfold slice ending
  rw [show w.length-j = i by omega, List.take_of_length_le (by simp [List.length_drop]; omega)]

theorem safe_snoc {k : Nat} (hk : 2 ≤ k) {w : Word} (hw : 2*k-2 ≤ w.length)
    (hs : Safe k w) (b : Bool) :
    Safe k (w++[b]) ↔ ∀ j, k ≤ j → j ≤ 2*k-2 → ulam (ending (w++[b]) j) = false := by
  have hl : (w++[b]).length = w.length+1 := by simp
  constructor
  · intro hh j hj hmax
    let i := (w++[b]).length-j
    have hi : 0 < i := by omega
    have he : i+j = (w++[b]).length := by omega
    have hz := hh i j hi (by omega) hj
    change ulam (slice (w++[b]) i j) = false at hz
    rwa [slice_end _ he] at hz
  · intro hh
    apply safeCheck_safe hk
    intro i j hi hij hj hmax
    change ulam (slice (w++[b]) i j) = false
    by_cases hold : i+j ≤ w.length
    · rw [slice_old _ _ hold]; exact hs i j hi hold hj
    · rw [slice_end _ (by omega)]; exact hh j hj hmax

theorem take_old (w : Word) (b : Bool) {j : Nat} (hj : j ≤ w.length) :
    (w++[b]).take j = w.take j := List.take_append_of_le_length hj

theorem step_suffix {k : Nat} (hk : 2 ≤ k) (w : Word) (b : Bool) {j : Nat}
    (hpos : 0 < j) (hj : j ≤ 2*k-2) :
    ending ((state k w).suffix ++ [b]) j = ending (w++[b]) j := by
  rw [end_append _ _ hpos,end_append _ _ hpos]
  change ending (ending w (2*k-3)) (j-1) ++ [b] = _
  rw [end_end w (by omega)]

theorem state_flag {k : Nat} (w : Word) {i : Nat} (hi : i < k-1) :
    (state k w).flags[i]! = ulam (w.take (w.length-(k-2)+i)) := by
  have hlen : (state k w).flags.length = k-1 := by simp [state]
  rw [getElem!_pos _ _ (by omega)]
  simp [state,hi]

theorem step_prefix_flag {k : Nat} (hk : 2 ≤ k) {w : Word} (hw : 2*k-2 ≤ w.length)
    (b : Bool) {i : Nat} (hi : i < k-1) :
    (state k w).flags[k-2-i]! = ulam ((w++[b]).take ((w++[b]).length-(i+1))) := by
  rw [state_flag _ (by omega)]
  have hl : (w++[b]).length = w.length+1 := by simp
  rw [take_old _ _ (by omega)]
  congr 2
  omega

theorem step_length {k : Nat} {w : Word} {b : Bool} (hk : 2 ≤ k) (hw : 2*k-2 ≤ w.length)
    (hs : Safe k (w++[b])) :
    ((List.range (k-1)).countP (fun i =>
      (state k w).flags[k-2-i]! &&
      ulam (ending ((state k w).suffix++[b]) (i+1))) == 1) = ulam (w++[b]) := by
  have hl : (w++[b]).length = w.length+1 := by simp
  rw [shortRule hk (by omega) hs]
  apply congrArg (fun z : Nat => z == 1)
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [step_prefix_flag hk hw b hi', step_suffix hk w b (by omega) (by omega)]
  rfl

theorem flags_len (k : Nat) (w : Word) : (state k w).flags.length = k-1 := by
  simp [state]

theorem flags_get (k : Nat) (w : Word) (i : Nat) (hi : i < (state k w).flags.length) :
    (state k w).flags[i] = ulam (w.take (w.length-(k-2)+i)) := by
  simp [state]

theorem flags_snoc {k : Nat} (hk : 2 ≤ k) {w : Word}
    (hw : 2*k-2 ≤ w.length) (b : Bool) :
    (state k (w++[b])).flags = (state k w).flags.drop 1 ++ [ulam (w++[b])] := by
  have hl : (w++[b]).length = w.length+1 := by simp
  have hd : ((state k w).flags.drop 1).length = k-2 := by
    simp only [List.length_drop,flags_len]; omega
  apply List.ext_getElem
  · simp only [flags_len,List.length_append,List.length_singleton,hd]; omega
  · intro i hi₁ hi₂
    rw [flags_get]
    by_cases hi : i < k-2
    · rw [List.getElem_append_left (by omega : i < ((state k w).flags.drop 1).length),
        List.getElem_drop, flags_get]
      rw [take_old _ _ (by omega)]
      congr 2
      omega
    · have hlast : i = k-2 := by
        rw [flags_len] at hi₁
        omega
      rw [List.getElem_concat_length (by omega)]
      rw [show (w++[b]).length-(k-2)+i = (w++[b]).length by omega, List.take_length]

theorem suffix_snoc {k : Nat} (hk : 3 ≤ k) (w : Word) (b : Bool)
    (hw : 2*k-2 ≤ w.length) :
    (state k (w++[b])).suffix = ((state k w).suffix ++ [b]).drop 1 := by
  change ending (w++[b]) (2*k-3) = (ending w (2*k-3)++[b]).drop 1
  have hd : 1 ≤ (ending w (2*k-3)).length := by
    simp only [ending,List.length_drop]; omega
  rw [end_append _ _ (by omega),List.drop_append_of_le_length hd]
  congr 1
  simp only [ending,List.drop_drop]
  congr 1
  omega

theorem step_sound {k : Nat} (hk : 3 ≤ k) {w : Word}
    (hw : 2*k-2 ≤ w.length) (hs : Safe k w) {b : Bool} {s' : State}
    (h : step k (state k w) b = some s') :
    Safe k (w++[b]) ∧ state k (w++[b]) = s' := by
  let x := (state k w).suffix ++ [b]
  let bad := (List.range (k-1)).any (fun i => ulam (ending x (k+i)))
  let count := (List.range (k-1)).countP (fun i =>
    (state k w).flags[k-2-i]! && ulam (ending x (i+1)))
  change (if bad then none else some ⟨x.drop 1, (state k w).flags.drop 1 ++ [count == 1]⟩) =
    some s' at h
  by_cases hb : bad = true
  · simp [hb] at h
  rw [if_neg hb,Option.some.injEq] at h
  have hs' : Safe k (w++[b]) := by
    rw [safe_snoc (by omega : 2 ≤ k) hw hs]
    intro j hj hmax
    have he := step_suffix (by omega : 2 ≤ k) w b (j:=j) (by omega) hmax
    rw [← he]
    cases hjU : ulam (ending x j)
    · rfl
    · exfalso
      apply hb
      dsimp only [bad]
      apply List.any_eq_true.mpr
      refine ⟨j-k,List.mem_range.mpr (by omega),?_⟩
      rwa [show k+(j-k) = j by omega]
  refine ⟨hs',?_⟩
  have hc : (count == 1) = ulam (w++[b]) :=
    step_length (by omega : 2 ≤ k) hw hs'
  rw [← h,hc]
  apply State.ext
  · exact suffix_snoc hk w b hw
  · exact flags_snoc (by omega : 2 ≤ k) hw b

theorem follow_sound {k : Nat} (hk : 3 ≤ k) {w : Word}
    (hw : 2*k-2 ≤ w.length) (hs : Safe k w) {bs : Word} {s' : State}
    (h : follow k (state k w) bs = some s') :
    Safe k (w++bs) ∧ state k (w++bs) = s' := by
  induction bs generalizing w with
  | nil => simp [follow] at h; simpa [h] using hs
  | cons b bs ih =>
    simp only [follow] at h
    cases ht : step k (state k w) b with
    | none => simp [ht] at h
    | some t =>
      obtain ⟨hst,hee⟩ := step_sound hk hw hs ht
      have hnext : follow k (state k (w++[b])) bs = some s' := by
        simpa [ht,hee] using h
      have hw' : 2*k-2 ≤ (w++[b]).length := by simp; omega
      simpa [List.append_assoc] using ih hw' hst hnext

theorem state_accepts {k : Nat} (hk : 2 ≤ k) {w : Word}
    (hw : 2*k-2 ≤ w.length) :
    (state k w).flags[k-2]! = ulam w := by
  rw [state_flag _ (by omega),show w.length-(k-2)+(k-2) = w.length by omega,List.take_length]

def checkSafe (k : Nat) (w : Word) : Bool :=
  (List.range w.length).all (fun i0 =>
    (List.range (k-1)).all (fun j0 =>
      let i := i0+1
      let j := k+j0
      !(decide (i+j ≤ w.length) && ulam (slice w i j))))

theorem checkSafe_correct {k : Nat} (hk : 2 ≤ k) {w : Word}
    (h : checkSafe k w = true) : Safe k w := by
  apply safeCheck_safe hk
  intro i j hi hij hj hmax
  unfold checkSafe at h
  have h1 := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (j-k) (List.mem_range.mpr (by omega))
  simp only [show i-1+1=i by omega,show k+(j-k)=j by omega,decide_eq_true hij,true_and,
    Bool.not_eq_true] at h2
  simpa [slice] using h2

#print axioms follow_sound
#print axioms paddingResidues

def base := seed ++ blockA

theorem weightedPadding (n r : Nat) (hn : 143 ≤ n) (hr : r ≤ 40) :
    ∃ (d a b : Nat), d < 4 ∧
      n = 33+(n-143)+r+12*a+32*b+([0,1,14,11] : List Nat)[d]! := by
  let d := (110-r)%4
  have hd : d < 4 := by omega
  let e := ([0,1,14,11] : List Nat)[d]!
  have he : e ≤ 14 ∧ e % 4 = d := by
    have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [e,h]
  have hp : 110-r-e = 4*((110-r-e)/4) := by
    have hd' : d = (110-r)%4 := rfl
    omega
  obtain ⟨a,b,hab⟩ := padSemigroup ((110-r-e)/4) (by omega)
  refine ⟨d,a,b,hd,?_⟩
  change n = 33+(n-143)+r+12*a+32*b+e
  omega

def endingT (d : Nat) : Word :=
  (["","1","11010011000101","11010011000"][d]!).toList.map (· == '1')

#print axioms weightedPadding

theorem step_complete {k : Nat} (hk : 3 ≤ k) {w : Word}
    (hw : 2*k-2 ≤ w.length) (hs : Safe k (w++[b])) :
    step k (state k w) b = some (state k (w++[b])) := by
  let x := (state k w).suffix ++ [b]
  let bad := (List.range (k-1)).any (fun i => ulam (ending x (k+i)))
  let count := (List.range (k-1)).countP (fun i =>
    (state k w).flags[k-2-i]! && ulam (ending x (i+1)))
  change (if bad then none else some ⟨x.drop 1, (state k w).flags.drop 1 ++ [count == 1]⟩) =
    some (state k (w++[b]))
  have hb : bad ≠ true := by
    intro h
    obtain ⟨i,hi,hu⟩ := List.any_eq_true.mp h
    have hj := List.mem_range.mp hi
    have he := step_suffix (by omega : 2 ≤ k) w b (j:=k+i) (by omega) (by omega)
    rw [he] at hu
    let t := (w++[b]).length-(k+i)
    have hlen : (w++[b]).length = w.length+1 := by simp
    have ht : 0 < t := by omega
    have htc : t+(k+i) = (w++[b]).length := by omega
    have hf := hs t (k+i) ht (by omega) (by omega)
    change ulam (slice (w++[b]) t (k+i)) = false at hf
    rw [slice_end _ htc, hu] at hf
    contradiction
  have hc : (count == 1) = ulam (w++[b]) :=
    step_length (by omega : 2 ≤ k) hw hs
  rw [if_neg hb,hc,Option.some.injEq]
  apply State.ext
  · exact (suffix_snoc hk w b hw).symm
  · exact (flags_snoc (by omega : 2 ≤ k) hw b).symm

theorem safe_prefix {k : Nat} {w u : Word} (hs : Safe k (w++u)) : Safe k w := by
  intro i j hi hij hj
  have hf := hs i j hi (by simp; omega) hj
  change ulam (slice (w++u) i j) = false at hf
  have he : slice (w++u) i j = slice w i j := by
    unfold slice
    rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length]
    simp [List.length_drop]; omega
  rw [he] at hf
  exact hf

theorem follow_complete {k : Nat} (hk : 3 ≤ k) {w : Word}
    (hw : 2*k-2 ≤ w.length) {bs : Word} (hs : Safe k (w++bs)) :
    follow k (state k w) bs = some (state k (w++bs)) := by
  induction bs generalizing w with
  | nil => simp [follow]
  | cons b bs ih =>
    have hf : Safe k ((w++[b])++bs) := by simpa [List.append_assoc] using hs
    have hw' : 2*k-2 ≤ (w++[b]).length := by simp; omega
    simp only [follow,step_complete hk hw (safe_prefix hf), Option.bind_some]
    simpa [List.append_assoc] using ih hw' hf

theorem follow_append {k : Nat} (s : State) (u v : Word) :
    follow k s (u++v) = (follow k s u).bind (fun t => follow k t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
    simp only [follow,List.cons_append,Option.bind_assoc]
    cases ht : step k s b with
    | none => rfl
    | some t => exact ih t

#print axioms follow_complete
#print axioms follow_append

structure TruthRow where
  len : Nat
  bits : Nat
  yes : Bool
  cuts : Array (Nat × Nat)
deriving Inhabited

def wordOfBits (len bits : Nat) : Word :=
  (List.range len).map (fun i => bits.testBit (len-1-i))

def TruthRow.word (r : TruthRow) : Word := wordOfBits r.len r.bits

def truthPair (a b : TruthRow) := decide (a.word ≠ b.word) && a.yes && b.yes

def checkCut (tab : Nat → TruthRow) (i k : Nat) : Bool :=
  let r := (tab i)
  let (a,b) := r.cuts[k]!
  let t := r.word.length-(k+1)
  decide (a < i ∧ b < i) &&
    decide ((tab a).word = r.word.take t) &&
    decide ((tab b).word = r.word.drop t)

def cutResult (tab : Nat → TruthRow) (r : TruthRow) (k : Nat) : Bool :=
  let (a,b) := r.cuts[k]!
  truthPair (tab a) (tab b)

def checkTruth (tab : Nat → TruthRow) (i : Nat) : Bool :=
  let r := (tab i)
  let ks := List.range (r.word.length-1)
  ks.all (checkCut tab i) &&
    (r.yes == (r.word.length == 1 || (ks.countP (cutResult tab r) == 1)))

theorem checked_truth (tab : Nat → TruthRow) (size : Nat)
    (h : ∀ i < size, checkTruth tab i = true) (i : Nat) (hi : i < size) :
    (tab i).yes = ulam (tab i).word := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let r := (tab i)
    let ks := List.range (r.word.length-1)
    have hf := h i hi
    change (ks.all (checkCut tab i) &&
      (r.yes == (r.word.length == 1 || (ks.countP (cutResult tab r) == 1)))) = true at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨hc,hv⟩ := hf
    have hval := beq_iff_eq.mp hv
    change r.yes = ulam r.word
    rw [hval,ulam_rule]
    by_cases h1 : r.word.length = 1
    · simp [h1]
    have hcount : ks.countP (cutResult tab r) = ks.countP (fun k => evalCut r.word (k+1)) := by
      apply List.countP_congr
      intro k hk
      have hk' := List.mem_range.mp hk
      have hh := List.all_eq_true.mp hc k hk
      let t := r.word.length-(k+1)
      let a := (r.cuts[k]!).1
      let b := (r.cuts[k]!).2
      change (decide (a < i ∧ b < i) && decide ((tab a).word = r.word.take t) &&
        decide ((tab b).word = r.word.drop t)) = true at hh
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      have ha := ih a hh.1.1.1 (by omega)
      have hb := ih b hh.1.1.2 (by omega)
      change truthPair (tab a) (tab b) = true ↔ evalCut r.word (k+1) = true
      unfold truthPair
      rw [ha,hb,hh.1.2,hh.2]
      simp [evalCut,if_pos (by omega : k+1 < r.word.length),t]
    rw [hcount]
    simp [h1,ks]

#print axioms checked_truth

def lookupTruth (tab : Nat → TruthRow) (size : Nat) (addr : Word → Nat) (w : Word) : Bool :=
  let i := addr w
  if i < size && (tab i).word == w then (tab i).yes
  else ulam w

theorem lookupTruth_eq (tab : Nat → TruthRow) (size : Nat) (h : ∀ i < size, checkTruth tab i = true)
    (addr : Word → Nat) : lookupTruth tab size addr = ulam := by
  funext w
  dsimp only [lookupTruth]
  split
  · rename_i he
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
    rw [checked_truth tab size h (addr w) he.1,he.2]
  · rfl

#print axioms lookupTruth_eq

theorem words_mem (n : Nat) (w : Word) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b bs =>
      cases b <;> simp [words,ih]

theorem subset_length_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (hn : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∈ ys := hs List.mem_cons_self
    have hh : as ⊆ ys.erase a := by
      intro x hx
      have hne : x ≠ a := by
        intro e
        exact hn.1 (e ▸ hx)
      rw [List.mem_erase_of_ne hne]
      exact hs (List.mem_cons_of_mem _ hx)
    have hle := ih hn.2 hh
    rw [List.length_erase_of_mem ha] at hle
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem candidate_count (n : Nat) (ws : List Word) (hn : ws.Nodup)
    (hg : ∀ w ∈ ws, w.length = n ∧ ulam w = true) :
    ws.length ≤ countUlam n := by
  unfold countUlam
  apply subset_length_of_nodup hn
  intro w hw
  exact List.mem_filter.mpr ⟨(words_mem n w).mpr (hg w hw).1,(hg w hw).2⟩

#print axioms candidate_count

def stateWith (ul : Word → Bool) (k : Nat) (w : Word) : State :=
  ⟨w.drop (w.length - (2*k-3)),
    (List.range (k-1)).map (fun i => ul (w.take (w.length-(k-2)+i)))⟩

def followWith (ul : Word → Bool) (k : Nat) : State → Word → Option State
  | s, [] => some s
  | s, b :: bs => (stepWith ul k s b).bind (fun s' => followWith ul k s' bs)

theorem followWith_original (k : Nat) (s : State) (w : Word) :
    followWith ulam k s w = follow k s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [followWith,follow,step]
    cases stepWith ulam k s b with
    | none => rfl
    | some t => exact ih t

def checkSafeWith (ul : Word → Bool) (k : Nat) (w : Word) : Bool :=
  (List.range w.length).all (fun i0 =>
    (List.range (k-1)).all (fun j0 =>
      let i := i0+1
      let j := k+j0
      !(decide (i+j ≤ w.length) && ul (slice w i j))))

theorem paddingBlocks (w A B T : Word) (k : Nat)
    (hA : follow k (state k w) A = some (state k w))
    (hB : follow k (state k w) B = some (state k w))
    (hT : follow k (state k w) T = some s) (a b : Nat) :
    follow k (state k w) ((List.replicate a A).flatten ++
      (List.replicate b B).flatten ++ T) = some s := by
  have repLoop (C : Word) (hC : follow k (state k w) C = some (state k w)) (n : Nat) :
      follow k (state k w) ((List.replicate n C).flatten) = some (state k w) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate_succ,follow_append,hC,ih]
  simp [follow_append,repLoop _ hA a,repLoop _ hB b,hT]

theorem flatten_replicate_length (w : Word) (n : Nat) :
    (List.replicate n w).flatten.length = w.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,Nat.mul_succ,Nat.add_comm]

theorem safe_cutoff_mono {k l : Nat} {w : Word} (h : k ≤ l)
    (hs : Safe k w) : Safe l w := by
  intro i j hi hij hj
  exact hs i j hi hij (by omega)

#print axioms paddingBlocks

def actualPad (a b d : Nat) : Word :=
  (List.replicate a blockA).flatten ++ (List.replicate b blockB).flatten ++ endingT d

theorem endingT_length {d : Nat} (hd : d < 4) :
    (endingT d).length = ([0,1,14,11] : List Nat)[d]! := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with h | h | h | h <;> subst d <;> decide

theorem actualPad_length (a b d : Nat) (hd : d < 4) :
    (actualPad a b d).length = 12*a + 32*b + ([0,1,14,11] : List Nat)[d]! := by
  simp only [actualPad,List.length_append,flatten_replicate_length,endingT_length hd]
  rfl

theorem pad_after_base
    (hs : Safe 11 base)
    (hA : follow 11 (state 11 base) blockA = some (state 11 base))
    (hB : follow 11 (state 11 base) blockB = some (state 11 base))
    (hT : ∀ d < 4, ∃ s', follow 11 (state 11 base) (endingT d) = some s' ∧ s'.flags[9]! = true)
    (a b d : Nat) (hd : d < 4) :
    ∃ s', follow 13 (state 13 base) (actualPad a b d) = some s' ∧ s'.flags[11]! = true := by
  obtain ⟨z,hz,hacc⟩ := hT d hd
  have hpad : follow 11 (state 11 base) (actualPad a b d) = some z :=
    paddingBlocks base _ _ _ _ hA hB hz a b
  have hbase20 : 2*11-2 ≤ base.length := by decide
  have hbase24 : 2*13-2 ≤ base.length := by decide
  obtain ⟨hs11,hz'⟩ := follow_sound (by decide : 3 ≤ 11) hbase20 hs hpad
  have hs13 := safe_cutoff_mono (by decide : 11 ≤ 13) hs11
  refine ⟨state 13 (base++actualPad a b d),follow_complete (by decide) hbase24 hs13,?_⟩
  have hw : 2*13-2 ≤ (base++actualPad a b d).length := by simp; omega
  have hww : 2*11-2 ≤ (base++actualPad a b d).length := by omega
  rw [state_accepts (by decide : 2 ≤ 13) hw, ← state_accepts (by decide : 2 ≤ 11) hww,hz']
  exact hacc

#print axioms pad_after_base

end UlamGrowth

