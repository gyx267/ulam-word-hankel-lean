import AltCharTwo
namespace AltDefect.CharTwo
open AltDefect.Matrix AltDefect.Columns

def tab : (k:Nat)→(Nat→Bool)→V k
  | 0,h=>h 0
  | k+1,h=>(tab k (fun j=>h (2*j)), tab k (fun j=>h (2*j+1)))
def coeff : (k:Nat)→V k→Nat→Bool
  | 0,x,_=>x
  | k+1,x,i=>if i%2=0 then coeff k x.1 (i/2) else coeff k x.2 (i/2)
def dot : (k:Nat)→(Nat→Bool)→V k→Bool
  | 0,h,x=>h 0 && x
  | k+1,h,x=>Bool.xor (dot k (fun i=>h (2*i)) x.1) (dot k (fun i=>h (2*i+1)) x.2)

theorem coeff0 (k)(x:V (k+1))(i:Nat) : coeff (k+1) x (2*i)=coeff k x.1 i := by
  simp [coeff,show (2*i)%2=0 by omega,show (2*i)/2=i by omega]
theorem coeff1 (k)(x:V (k+1))(i:Nat) : coeff (k+1) x (2*i+1)=coeff k x.2 i := by
  simp [coeff,show (2*i+1)%2≠0 by omega,show (2*i+1)/2=i by omega]

theorem const_tab (k:Nat)(h:Nat→Bool) : constant k (tab k h)=h 0 := by
  induction k generalizing h with
  | zero=>rfl
  | succ k ih=>simp [constant,tab,ih]
theorem coeff_add (k)(x y:V k)(i:Nat) : coeff k (add k x y) i=Bool.xor (coeff k x i) (coeff k y i) := by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>by_cases h:i%2=0 <;> simp [coeff,add,ih,h]
theorem dot_zero (k)(x:V k):dot k (fun _=>false) x=false := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [dot,ih]
theorem dot_congr (k)(f g:Nat→Bool)(x:V k)(h:∀j,j<2^k→f j=g j) : dot k f x=dot k g x := by
  induction k generalizing f g with
  | zero=>simp only [dot,h 0 (by decide)]
  | succ k ih=>
    simp only [dot]
    rw [ih _ _ x.1 (by intro j hj;apply h;rw [Nat.pow_succ];omega)]
    rw [ih _ _ x.2 (by intro j hj;apply h;rw [Nat.pow_succ];omega)]

def Sub (b i:Nat) : Prop := ∀ t, b.testBit t=true→i.testBit t=true
theorem and_self_iff (b i:Nat) : (b&&&i)=b ↔ Sub b i := by
  constructor
  · intro h j hj
    have e:=congrArg (fun n:Nat=>n.testBit j) h
    simpa only [Nat.testBit_and,hj,Bool.true_and] using e
  · intro h
    apply Nat.eq_of_testBit_eq;intro j
    by_cases e:b.testBit j=true
    · simp [e,h j e]
    · cases p:b.testBit j <;> simp_all

theorem sub_split (b i:Nat):Sub b i ↔ (b%2=1→i%2=1) ∧ Sub (b/2) (i/2) := by
  constructor
  · intro h
    constructor
    · simpa [Nat.testBit_zero] using h 0
    · intro j
      simpa only [Nat.testBit_div_two] using h (j+1)
  · rintro ⟨h,g⟩ j
    cases j with
    | zero => simpa [Nat.testBit_zero] using h
    | succ j=>simpa only [Nat.testBit_succ] using g j

def rwgt (h:Nat→Bool)(i b:Nat) : Bool := if (b&&&i)=b then h (i-b) else false

theorem parity_row (h:Nat→Bool)(i b:Nat)(a c:Bool) :
 rwgt h (2*i+a.toNat) (2*b+c.toNat)=
    if c && !a then false else rwgt (fun j=>h (2*j+(Bool.xor a c).toNat)) i b := by
  have hsub : Sub (2*b+c.toNat) (2*i+a.toNat) ↔ ((c=true→a=true) ∧ Sub b i) := by
    have d₁ : (2*b+c.toNat)/2=b := by cases c <;> simp <;> omega
    have d₂ : (2*i+a.toNat)/2=i := by cases a <;> simp <;> omega
    have m₁ : (2*b+c.toNat)%2=c.toNat := by cases c <;> simp <;> omega
    have m₂ : (2*i+a.toNat)%2=a.toNat := by cases a <;> simp <;> omega
    rw [sub_split,d₁,d₂,m₁,m₂]
    cases a <;> cases c <;> simp
  unfold rwgt
  by_cases hs:Sub b i
  · rw [if_pos ((and_self_iff b i).mpr hs)]
    have le:=Nat.le_of_testBit hs
    by_cases ht:c=true→a=true
    · rw [if_pos ((and_self_iff _ _).mpr (hsub.mpr ⟨ht,hs⟩))]
      cases a <;> cases c <;> simp_all <;> congr 1 <;> omega
    · rw [if_neg (fun e=>ht (hsub.mp ((and_self_iff _ _).mp e)).1)]
      cases a <;> cases c <;> simp_all
  · rw [if_neg (fun e=>hs ((and_self_iff _ _).mp e)),
      if_neg (fun e=>hs (hsub.mp ((and_self_iff _ _).mp e)).2)]
    simp

theorem row00 (h:Nat→Bool)(i b:Nat):rwgt h (2*i) (2*b)=rwgt (fun j=>h (2*j)) i b := by
  simpa using parity_row h i b false false
theorem row01 (h:Nat→Bool)(i b:Nat):rwgt h (2*i) (2*b+1)=false := by
  simpa using parity_row h i b false true
theorem row10 (h:Nat→Bool)(i b:Nat):rwgt h (2*i+1) (2*b)=rwgt (fun j=>h (2*j+1)) i b := by
  simpa using parity_row h i b true false
theorem row11 (h:Nat→Bool)(i b:Nat):rwgt h (2*i+1) (2*b+1)=rwgt (fun j=>h (2*j)) i b := by
  simpa using parity_row h i b true true

theorem mul_dot (k:Nat)(h:Nat→Bool)(x:V k)(i:Nat)(hi:i<2^k) :
   coeff k (mul k (tab k h) x) i=dot k (rwgt h i) x := by
  induction k generalizing i h with
  | zero=>have e:i=0:=by simpa using hi
          subst i
          rfl
  | succ k ih=>
    have q:i/2<2^k := by rw [Nat.pow_succ] at hi;omega
    have e:i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
    rcases e with e|e
    · conv => lhs;arg 3;rw [e]
      conv => rhs;arg 2;arg 2;rw [e]
      simp only [coeff0,mul,tab,ih _ _ _ q,dot,row00,row01,dot_zero,Bool.xor_false]
    · conv => lhs;arg 3;rw [e]
      conv => rhs;arg 2;arg 2;rw [e]
      simp only [coeff1,mul,tab,coeff_add,ih _ _ _ q,dot,row10,row11]

def hweight (k t:Nat) : Bool := decide ((2^k-t)%3≠2)
def boolMatrix (k)(x:V k)(r:Nat) : Bool := dot k (entry r) x

theorem rwgt_entry (k i b:Nat)(hi:i<2^k)(hb:b<2^k) :
    rwgt (hweight k) i b=entry (rev k i) b := by
  apply Bool.eq_iff_iff.mpr
  rw [rev_entry _ _ _ hi hb]
  change (rwgt _ i b=true) ↔ (rev k i+b+1)%3≠2 ∧ Sub b i
  by_cases h:Sub b i
  · have le:=Nat.le_of_testBit h
    have e:rev k i+b+1=2^k-(i-b) := by unfold rev;omega
    unfold rwgt
    rw [if_pos ((and_self_iff _ _).mpr h),e]
    simp [hweight,h]
  · unfold rwgt
    rw [if_neg (fun e=>h ((and_self_iff _ _).mp e))]
    simp [h]
theorem matrix_layer (k)(x:V k)(i:Nat)(hi:i<2^k) :
   coeff k (mul k (tab k (hweight k)) x) i=boolMatrix k x (rev k i) := by
   rw [mul_dot _ _ _ _ hi];apply dot_congr;intro b hb;exact rwgt_entry k i b hi hb

theorem coeff_zero (k i:Nat) : coeff k (zero k) i=false := by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>simp [coeff,zero,ih]

theorem ext_zero (k)(x:V k) : x=zero k ↔ ∀i,i<2^k→coeff k x i=false := by
  constructor
  · rintro rfl i _;exact coeff_zero _ _
  · induction k with
    | zero=>intro h;exact h 0 (by decide)
    | succ k ih=>
      intro h
      have hl:x.1=zero k := by
        apply ih;intro i hi
        exact (coeff0 k x i) ▸ h (2*i) (by rw [Nat.pow_succ];omega)
      have hr:x.2=zero k := by
        apply ih;intro i hi
        exact (coeff1 k x i) ▸ h (2*i+1) (by rw [Nat.pow_succ];omega)
      exact Prod.ext hl hr

theorem literal_kernel_iff (k)(x:V k) :
 (∀r,r<2^k→boolMatrix k x r=false) ↔ mul k (tab k (hweight k)) x=zero k := by
  rw [ext_zero]
  constructor
  · intro f i hi; rw [matrix_layer _ _ _ hi];exact f _ (rev_lt _ _)
  · intro f r hr
    have h:=f (rev k r) (rev_lt _ _)
    rw [matrix_layer _ _ _ (rev_lt _ _),rev_rev _ _ hr] at h;exact h

def u (d:Nat) : V (2*d) := tab (2*d) (fun j=>hweight (2*d+1) (2*j))
def v (d:Nat) : V (2*d) := tab (2*d) (fun j=>hweight (2*d+1) (2*j+1))

theorem odd_literal_kernel_graph (d:Nat)(x y:V (2*d)) :
 (∀r,r<2^(2*d+1) → boolMatrix (2*d+1) (x,y) r=false) ↔
   x=mul (2*d) (v d) (mul (2*d) (u d) y) := by
  rw [literal_kernel_iff]
  have m:(2^(2*d+1))%3=2 := by rw [Nat.pow_succ,Nat.mul_mod,mod_even]
  have pos:=Nat.two_pow_pos (2*d+1)
  apply kernel_graph
  · rw [const_tab];simp [hweight,m]
  · rw [const_tab];simp [hweight,show (2^(2*d+1)-1)%3≠2 by omega]

#print axioms odd_literal_kernel_graph
end AltDefect.CharTwo
