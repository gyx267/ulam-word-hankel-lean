import SingleOne
namespace UlamEndpoint
open UlamGrowth UlamStructure
def pad (a : Nat) (v : Word) := zeros a ++ v

theorem cut_inside (a : Nat) (v : Word) (l : Nat)
    (_hl : 0 < l) (hm : l < v.length) :
    evalCut (pad a v) l =
    (decide (pad a (v.take (v.length-l)) ≠ v.drop (v.length-l)) &&
      ulam (pad a (v.take (v.length-l))) && ulam (v.drop (v.length-l))) := by
  have hlen : (pad a v).length = a+v.length := by simp [pad]
  have hj : a+v.length-l = (zeros a).length+(v.length-l) := by simp; omega
  simp only [evalCut, hlen, if_pos (by omega : l < a+v.length), hj]
  simp only [pad, List.take_append, List.drop_append]

theorem cut_padding (a : Nat) (v : Word) (l : Nat) (hv : true ∈ v)
    (hl : v.length ≤ l) (hm : l < a+v.length) :
    evalCut (pad a v) l =
      (decide (a+v.length-l = 1) && ulam (pad (a-(a+v.length-l)) v)) := by
  have hlen : (pad a v).length = a+v.length := by simp [pad]
  let j := a+v.length-l
  have hj : j ≤ a := by dsimp [j]; omega
  have ht : (pad a v).take j = zeros j := by
    rw [pad, List.take_append_of_le_length (by simpa using hj)]
    simp [zeros, Nat.min_eq_left hj]
  have hd : (pad a v).drop j = pad (a-j) v := by
    rw [pad, List.drop_append_of_le_length (by simpa using hj)]
    simp [zeros, pad]
  have hn : zeros j ≠ pad (a-j) v := by
    intro h
    have ht : true ∈ pad (a-j) v := by simp [pad,hv]
    rw [←h] at ht
    simp [zeros] at ht
  simp only [evalCut, hlen, if_pos hm]
  change (decide ((pad a v).take j ≠ (pad a v).drop j) &&
    ulam ((pad a v).take j) && ulam ((pad a v).drop j)) = _
  rw [ht, hd, ulam_zeros]
  simp [hn,j]

theorem evalCut_count (a : Nat) (v : Word) (hv : true ∈ v) (hvlen : 1 ≤ v.length) :
    ulam (pad (a+1) v) =
       (((List.range (v.length-1)).countP (fun k => evalCut (pad (a+1) v) (k+1))) +
         (if ulam (pad a v) then 1 else 0) == 1) := by
  rw [ulam_rule]
  have hlen : (pad (a+1) v).length = a+1+v.length := by simp [pad]
  simp only [hlen, if_neg (by omega : a+1+v.length ≠ 1)]
  rw [show a+1+v.length-1 = v.length-1+a+1 by omega,
      List.range_succ, List.range_add, List.countP_append, List.countP_append]
  have hz : ((List.range a).map ((v.length-1)+·)).countP
      (fun k => evalCut (pad (a+1) v) (k+1)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    rw [cut_padding (a+1) v _ hv (by omega) (by omega)]
    simp [show a+1+v.length-(v.length-1+j+1) ≠ 1 by omega]
  have hlast : evalCut (pad (a+1) v) (v.length-1+a+1) = ulam (pad a v) := by
    rw [cut_padding (a+1) v _ hv (by omega) (by omega)]
    simp [show a+1+v.length-(v.length-1+a+1) = 1 by omega]
  simp [hz, hlast, List.countP_cons, List.countP_nil]

@[simp] theorem pad_single (a : Nat) : pad a [true] = oneWord a 0 := by
  simp [pad,oneWord,zeros]
@[simp] theorem ulam_pad_single (a : Nat) : ulam (pad a [true]) = true := by simp [leftBoundary]
theorem ulam_pad_11 (a : Nat) : ulam (pad a [true,true]) = decide (a%2=1) := by
  induction a with
  | zero =>
    rw [ulam_rule]
    simp [pad, zeros, evalCut, List.range_succ]
  | succ a ih =>
    rw [evalCut_count a [true,true] (by simp) (by decide)]
    have hc := cut_inside (a+1) [true,true] 1 (by decide) (by decide)
    have hn : pad (a+1) [true] ≠ [true] := by
      intro he
      have hl := congrArg List.length he
      simp [pad] at hl
    simp only [List.length_cons,List.length_nil, Nat.reduceAdd,Nat.reduceSub, List.take_succ_cons,List.take_zero,
      List.drop_succ_cons,List.drop_zero] at hc
    have hcut : evalCut (pad (a+1) [true,true]) 1 = true := by
      rw [hc, ulam_pad_single, ulam_singleton]
      rw [decide_eq_true hn]; rfl
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,
      List.range_succ,List.range_zero,List.nil_append,List.countP_cons,List.countP_nil,
      hcut,ih,Nat.zero_add]
    by_cases h : a % 2 = 1
    · have hn : (a+1)%2 ≠ 1 := by omega
      simp [h,hn]
    · have hp : (a+1)%2 = 1 := by omega
      simp [h,hp]
#print axioms ulam_pad_11

theorem pad10 (a : Nat) : pad a [true,false] = oneWord a 1 := by
  simp [pad,oneWord,zeros]

theorem ulam_pad_10 (a : Nat) : ulam (pad a [true,false]) = decide (a%2=0) := by
  rw [pad10,literal_single_one_disjoint]
  let q := a/2
  have hq : a = 2*q ∨ a = 2*q+1 := by dsimp [q]; omega
  rcases hq with h | h <;> rw [h]
  · have h' := digits01 q 0
    simp [noCarry]
  · have h' := digits11 q 0
    simp [noCarry]

theorem pad100 (a : Nat) : pad a [true,false,false] = oneWord a 2 := by
  simp [pad,oneWord,zeros]

theorem ulam_pad_100 (a : Nat) : ulam (pad a [true,false,false]) = decide (a/2%2=0) := by
  rw [pad100,literal_single_one_disjoint]
  let q := a/2
  have hq : a = 2*q ∨ a = 2*q+1 := by dsimp [q]; omega
  rcases hq with h | h <;> rw [h]
  · have h' := digits00 q 1
    have hq' : noCarry q 1 = decide (q%2=0) := by
      rw [← ulam_pad_10, pad10, literal_single_one_disjoint]
    rw [show 2 = 2*1 by decide, h', hq']
    simp
  · have h' := digits10 q 1
    have hq' : noCarry q 1 = decide (q%2=0) := by
      rw [← ulam_pad_10, pad10, literal_single_one_disjoint]
    rw [show 2 = 2*1 by decide, h', hq']
    congr 2
    omega

#print axioms ulam_pad_10
#print axioms ulam_pad_100

def bitCount (x : Bool) : Nat := if x then 1 else 0

theorem cut3first (a : Nat) (x y z : Bool) :
    evalCut (pad a [x,y,z]) 1 =
    (decide (pad a [x,y] ≠ [z]) && ulam (pad a [x,y])) := by
  have h := cut_inside a [x,y,z] 1 (by decide) (by simp)
  simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,
    List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    ulam_singleton,Bool.and_true] using h

theorem cut3second (a : Nat) (x y z : Bool) :
    evalCut (pad a [x,y,z]) 2 =
    (decide (pad a [x] ≠ [y,z]) && ulam (pad a [x]) && ulam [y,z]) := by
  have h := cut_inside a [x,y,z] 2 (by decide) (by simp)
  exact h

theorem pad3_count (a : Nat) (x y z : Bool) (hv : true ∈ ([x,y,z] : Word)) :
    ulam (pad (a+1) [x,y,z]) =
    (bitCount (evalCut (pad (a+1) [x,y,z]) 2) +
     bitCount (evalCut (pad (a+1) [x,y,z]) 1) +
     bitCount (ulam (pad a [x,y,z])) == 1) := by
  rw [evalCut_count a [x,y,z] hv (by simp)]
  simp [bitCount,List.range_succ,List.countP_cons]
theorem pad2_ne_single (a : Nat) (x y z : Bool) : pad a [x,y] ≠ [z] := by
  intro h
  have hl := congrArg List.length h
  simp [pad] at hl

theorem pad1_ne_double (a : Nat) (x y : Bool) (ha : 2 ≤ a) :
    pad a [true] ≠ [x,y] := by
  intro h
  have hl := congrArg List.length h
  simp [pad] at hl
  omega

theorem ulam_pad_101 (a : Nat) :
    ulam (pad a [true,false,true]) = decide (3 ≤ a ∧ a%2=1) := by
  induction a with
  | zero =>
    rw [ulam_rule]
    have hh : ulam [true,false] = true := by simpa [pad,zeros] using ulam_pad_10 0
    have hl : ulam [false,true] = true := by simpa [pad,zeros] using ulam_pad_single 1
    simp [evalCut, pad, zeros, List.range_succ, hh, hl]
  | succ a ih =>
    rw [pad3_count a true false true (by simp), cut3first, cut3second, ih]
    have hl : ulam [false,true] = true := by simpa [pad,zeros] using ulam_pad_single 1
    have hcut :
        (decide (pad (a+1) [true] ≠ [false,true])) = decide (0 < a) := by
      by_cases h : a = 0
      · subst a
        rfl
      · have hn := pad1_ne_double (a+1) false true (by omega)
        rw [decide_eq_true hn, decide_eq_true (by omega : 0<a)]
    simp only [hcut,hl,ulam_pad_single,pad2_ne_single,decide_true,Bool.true_and,
      Bool.and_true,ulam_pad_10]
    by_cases hₐ : a%2=1
    · have h₀ : (a+1)%2=0 := by omega
      have h₁ : (a+1)%2≠1 := by omega
      have hpos : 0 < a := by omega
      simp [hₐ,h₀,h₁,hpos,bitCount,pad2_ne_single]; split <;> omega
    · have h₀ : (a+1)%2≠0 := by omega
      have h₁ : (a+1)%2=1 := by omega
      by_cases hzero : a = 0
      · subst a
        rfl
      · have hpos : 0 < a := by omega
        have hge : 3 ≤ a+1 := by omega
        simp [hₐ,h₀,h₁,hge,hpos,bitCount]

theorem ulam_pad_110 (a : Nat) :
    ulam (pad a [true,true,false]) = decide (a%2=0) := by
  induction a with
  | zero =>
    rw [ulam_rule]
    have hh : ulam [true,false] = true := by simpa [pad,zeros] using ulam_pad_10 0
    have hl : ulam [true,true] = false := by simpa [pad,zeros] using ulam_pad_11 0
    simp [evalCut, pad, zeros, List.range_succ, hh, hl]
  | succ a ih =>
    rw [pad3_count a true true false (by simp), cut3first, cut3second, ih]
    have hl : ulam [true,false] = true := by simpa [pad,zeros] using ulam_pad_10 0
    have hn : pad (a+1) [true] ≠ [true,false] := by
      by_cases h : a = 0
      · subst a
        decide
      · exact pad1_ne_double (a+1) true false (by omega)
    simp only [hn,hl,ulam_pad_single,pad2_ne_single,decide_true,Bool.true_and,
      Bool.and_true,ulam_pad_11]
    by_cases hₐ : a%2=1
    · have h₀ : a%2≠0 := by omega
      have h₁ : (a+1)%2=0 := by omega
      have h₂ : (a+1)%2≠1 := by omega
      simp [h₀,h₁,h₂,bitCount,pad2_ne_single, (show oneWord (a+1) 0 ≠ [true,false] by simpa only [pad_single] using hn)]
    · have h₀ : a%2=0 := by omega
      have h₁ : (a+1)%2≠0 := by omega
      have h₂ : (a+1)%2=1 := by omega
      simp [h₀,h₁,h₂,bitCount,pad2_ne_single, (show oneWord (a+1) 0 ≠ [true,false] by simpa only [pad_single] using hn)]
#print axioms ulam_pad_101
#print axioms ulam_pad_110

def wordValue : Word → Nat
  | [] => 0
  | b::w => (if b then 2^w.length else 0) + wordValue w

theorem wordValue_bound (w : Word) : wordValue w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [wordValue,Nat.pow_succ] <;> omega

theorem wordValue_inj (u v : Word) (hLen : u.length = v.length)
    (hVal : wordValue u = wordValue v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hLen
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at hLen
      have hU := wordValue_bound u
      have hV := wordValue_bound v
      rw [←hLen] at hV
      cases a <;> cases b <;> simp [wordValue,←hLen] at hVal
      · rw [ih v hLen hVal]
      · omega
      · omega
      · have h' : wordValue u = wordValue v := by omega
        rw [ih v hLen h']

@[simp] theorem wordValue_pad (a : Nat) (w : Word) : wordValue (pad a w) = wordValue w := by
  induction a with
  | zero => simp [pad,zeros]
  | succ a ih =>
    change wordValue (false::pad a w)=wordValue w
    simp [wordValue,ih]

def Accepted (n x : Nat) : Prop :=
  ∃ w : Word, w.length = n ∧ wordValue w = x ∧ ulam w = true

theorem accepted_iff (n x : Nat) (w : Word) (hLen : w.length = n)
    (hVal : wordValue w = x) : Accepted n x ↔ ulam w = true := by
  constructor
  · rintro ⟨v,hvLen,hvVal,hv⟩
    have h := wordValue_inj v w (hvLen.trans hLen.symm) (hvVal.trans hVal.symm)
    simpa only [h] using hv
  · intro h
    exact ⟨w,hLen,hVal,h⟩

def witness (n x : Nat) : Word :=
  match x with
  | 0 => pad n []
  | 1 => pad (n-1) [true]
  | 2 => pad (n-2) [true,false]
  | 3 => pad (n-2) [true,true]
  | 4 => pad (n-3) [true,false,false]
  | 5 => pad (n-3) [true,false,true]
  | 6 => pad (n-3) [true,true,false]
  | _ => []

def firstThree (n : Nat) : List Nat :=
  match n%4 with
  | 0 => [1,2,4]
  | 1 => [1,3,6]
  | 2 => [1,2,5]
  | _ => [1,3,4]

theorem firstThree_classification (n x : Nat) (hn : 6 ≤ n)
    (hx : x ≤ (firstThree n).getLast!) :
    Accepted n x ↔ x ∈ firstThree n := by
  let w := witness n x
  have hc : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  have hx' : x ≤ 6 := by
    rcases hc with h|h|h|h <;> simp [firstThree,h] at hx <;> omega
  have hcases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
  have hl : w.length = n := by
    rcases hcases with h|h|h|h|h|h|h <;> simp [w,witness,h,pad] <;> omega
  have hv : wordValue w = x := by
    rcases hcases with h|h|h|h|h|h|h <;> simp only [w,witness,h,wordValue_pad] <;> decide
  rw [accepted_iff n x w hl hv]
  rcases hc with h|h|h|h <;>
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [w,witness,ulam_pad_single,ulam_pad_10,ulam_pad_11,ulam_pad_100,
    ulam_pad_101,ulam_pad_110,decide_eq_true_eq,firstThree,h] <;>
  simp [firstThree,h,pad,ulam_zeros] at hx ⊢ <;> omega

#print axioms firstThree_classification

def Consecutive (n a b : Nat) : Prop :=
  a < b ∧ Accepted n a ∧ Accepted n b ∧
  ∀ x, a < x → x < b → ¬Accepted n x

def gapPair (n : Nat) : Nat × Nat :=
  match n%4 with
  | 0 => (1,2)
  | 1 => (2,3)
  | 2 => (1,3)
  | _ => (2,1)

theorem initial_gaps (n : Nat) (hn : 6 ≤ n) :
    Consecutive n 1 (1+(gapPair n).1) ∧
    Consecutive n (1+(gapPair n).1) (1+(gapPair n).1+(gapPair n).2) ∧
    ∀ x, x < 1 → ¬Accepted n x := by
  have hc : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  have hz : ∀ x, x < 1 → ¬Accepted n x := by
    intro x hx ha
    have h0 : x = 0 := by omega
    subst x
    have hc0 : 0 ≤ (firstThree n).getLast! := Nat.zero_le _
    have h := (firstThree_classification n 0 hn hc0).1 ha
    rcases hc with r|r|r|r <;> simp [firstThree,r] at h
  refine ⟨?_,?_,hz⟩
  all_goals rcases hc with h|h|h|h <;>
    simp only [gapPair,h,Consecutive,Nat.reduceAdd,Nat.reduceLT,true_and] <;>
    repeat' apply And.intro
  all_goals
    first
    | rw [firstThree_classification n _ hn (by simp [firstThree,h])]
      simp [firstThree,h]
    | intro x hx
      intro hy
      rw [firstThree_classification n x hn (by simp [firstThree,h]; omega)]
      simp [firstThree,h] <;> omega

#print axioms initial_gaps

end UlamEndpoint
