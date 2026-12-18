import MKAllTypes
namespace UlamMarkov64

/- Summation over an interval of length 2^d of literal type contributions. -/
def sumCells (s : Nat → Audit) : Nat → Nat → Audit
 | 0,j => s j
 | d+1,j => plusAudit (sumCells s d j) (sumCells s d (j+2^d))
def sumRows (s : Nat → Audit) : Nat → Audit
 | 0 => {}
 | n+1 => plusAudit (sumRows s n) (sumCells s 6 (64*n))
def cellPair (x y : Triple) : Audit := checkCell y (checkCell x {})
def rawPair (p : Pair) (j : Nat) := cellPair (raw p false j) (raw p true j)
theorem zeroPlus : plusAudit {} {} = {} := rfl
theorem sumCells_congr (s z : Nat → Audit) (d i j : Nat)
 (h : ∀ k, k<2^d → s (i+k)=z (j+k)) : sumCells s d i = sumCells z d j := by
  induction d generalizing i j with
  | zero => simpa [sumCells] using h 0 (by decide)
  | succ d ih =>
    simp only [sumCells]
    have he : 2^(d+1)=2^d+2^d := by rw [Nat.pow_succ];omega
    apply plusAudit_congr
    · exact ih _ _ (fun k hk => h k (by omega))
    · apply ih; intro k hk; simpa [Nat.add_assoc] using h (2^d+k) (by omega)
theorem sumCells_zero (d i : Nat) : sumCells (fun _ => {}) d i = {} := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [sumCells,ih,zeroPlus]
theorem parts_tally (d : Nat) (p : Pair) : parts d p = sumCells (rawPair p) d 0 := by
  induction d generalizing p with
  | zero => rcases p with ⟨u,v⟩;simp [parts,sumCells,rawPair,cellPair,raw,down]
  | succ d ih =>
    rcases p with ⟨u,v⟩
    by_cases emp : (u == (⟨0,0,0⟩:Triple) && v == (⟨0,0,0⟩:Triple))=true
    · simp at emp; obtain ⟨rfl,rfl⟩ := emp
      change {} = sumCells _ (d+1) 0
      have hfun : rawPair ((⟨0,0,0⟩ : Triple),⟨0,0,0⟩) = (fun _ => {}) := by
        funext k;simp [rawPair,raw,cellPair,down,digit,checkCell]
      rw [hfun,sumCells_zero]
    · simp only [parts,emp,ite_false,Bool.false_eq_true,ih,sumCells]
      apply plusAudit_congr
      · apply sumCells_congr; intro k hk; simp only [rawPair,Nat.zero_add]
        rw [raw_low (u,v) _ _ hk,raw_low (u,v) _ _ hk]
      · apply sumCells_congr; intro k _;simp only [rawPair,Nat.zero_add]
        rw [raw_high (u,v),raw_high (u,v)]
theorem rows_tally (p : Pair) (n : Nat) : rows p n = sumRows (rawPair p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change plusAudit (rows p n) (parts 6 (fromState p n)) = plusAudit (sumRows (rawPair p) n) _
    apply plusAudit_congr ih
    rw [parts_tally]
    apply sumCells_congr;intro k hk
    change k<64 at hk
    simp only [rawPair,Nat.zero_add,raw_row p n _ hk]

def actualIndex (f e : Bool) (j : Nat) : Triple :=
 ⟨(words 63).countP (testWord f e .z j),(words 63).countP (testWord f e .o j),
  (words 63).countP (testWord f e .t j)⟩
def literalCell (f : Bool) (j : Nat) :=
 cellPair (actualIndex f false j) (actualIndex f true j)
def literalCensus : Audit := plusAudit (sumRows (literalCell false) 65) (sumRows (literalCell true) 65)
theorem cellPair_comm (x y : Triple) : cellPair x y = cellPair y x := by
  by_cases hx : x.a+x.b+x.c=0 <;> by_cases hy : y.a+y.b+y.c=0 <;>
    simp only [cellPair,checkCell,hx,hy,if_pos,if_neg,not_false_eq_true,Nat.zero_add] <;>
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
theorem checkCell_perm (x : Triple) (a : Audit) : checkCell (perm0 x) a=checkCell x a := by
  rcases x with ⟨u,v,w⟩
  simp [checkCell,perm0,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm]
theorem literalCell_raw (f : Bool) : literalCell f = rawPair (state 63) := by
  funext j
  have h0 : ∀ e, actualIndex false e j=raw (state 63) e j := by
    intro e;rw [raw_eq_freq];simp [actualIndex,frequencies,count_index]
  have h1 : ∀ e, actualIndex true e j=perm0 (raw (state 63) (!e) j) := by
    intro e;rw [raw_eq_freq];simp [actualIndex,frequencies,true_count,count_index,perm0,cr]
  cases f
  · simp [literalCell,rawPair,h0]
  · simp only [literalCell,h1,Bool.not_false,Bool.not_true,rawPair,cellPair,checkCell_perm]
    exact cellPair_comm _ _

theorem bounds_both (f : Bool) (w : List Bool) :
 (labelFrom f w).ones ≤ w.length ∧ (labelFrom f w).changes ≤ w.length := by
  induction w with
  | nil => cases f <;> decide
  | cons b w ih =>
    simp only [labelFrom,updFrom,List.length_cons]
    split <;> split <;> omega
theorem witness_tight (q : Triple) (hq : q=⟨0,90,30⟩) :
 let n := q.a+q.b+q.c
 let cross := q.a*q.b+q.b*q.c+q.c*q.a
 0<cross ∧ 16*(q.a*q.a+q.b*q.b+q.c*q.c)=7*n*n+16*cross := by
  subst q;decide

theorem all_literal_64_census_and_sharp :
 literalCensus = ⟨2^64,4034,2052,0⟩ ∧
 (∀ (f e : Bool) (h t : Nat), h≤63 → t≤63 → good (actualGroup f e h t)) ∧
 actualGroup false true 3 3 = ⟨0,90,30⟩ := by
 constructor
 · unfold literalCensus
   rw [literalCell_raw,literalCell_raw,←rows_tally,fixed_first_arithmetic]
   rfl
 · exact all_literal_types_sharp
#print axioms all_literal_64_census_and_sharp
end UlamMarkov64
