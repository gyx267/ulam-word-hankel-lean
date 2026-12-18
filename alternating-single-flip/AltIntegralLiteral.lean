import AltIntegralAlgebra
namespace AltDefect.Integral
open AltDefect.Matrix
open AltDefect.CharTwo (rwgt row00 row01 row10 row11 hweight rwgt_entry)

def tab : (k:Nat)→(Nat→Int)→V k
 | 0,h=>h 0
 | k+1,h=>(tab k (fun j=>h (2*j)), tab k (fun j=>h (2*j+1)))
def bit (b:Bool) : Int := if b then 1 else 0
def tbit (k)(h:Nat→Bool) : V k := tab k (fun j=>bit (h j))
theorem tbit_succ (k)(h:Nat→Bool) : tbit (k+1) h=(tbit k (fun j=>h (2*j)),tbit k (fun j=>h (2*j+1))) := rfl
def coeff : (k:Nat)→V k→Nat→Int
  | 0,x,_=>x
  | k+1,x,i=>if i%2=0 then coeff k x.1 (i/2) else coeff k x.2 (i/2)
def dot : (k:Nat)→(Nat→Bool)→V k→Int
  | 0,h,x=>if h 0 then x else 0
  | k+1,h,x=>dot k (fun i=>h (2*i)) x.1 + dot k (fun i=>h (2*i+1)) x.2

theorem coeff0 (k)(x:V (k+1))(i:Nat) : coeff (k+1) x (2*i)=coeff k x.1 i := by
  simp [coeff,show (2*i)%2=0 by omega,show (2*i)/2=i by omega]
theorem coeff1 (k)(x:V (k+1))(i:Nat) : coeff (k+1) x (2*i+1)=coeff k x.2 i := by
  simp [coeff,show (2*i+1)%2≠0 by omega,show (2*i+1)/2=i by omega]

theorem const_tab (k:Nat)(h:Nat→Int) : constant k (tab k h)=h 0 := by
  induction k generalizing h with
  | zero=>rfl
  | succ k ih=>simp [constant,tab,ih]
theorem coeff_add (k)(x y:V k)(i:Nat) : coeff k (add k x y) i=coeff k x i + coeff k y i := by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>by_cases h:i%2=0 <;> simp [coeff,add,ih,h]
theorem dot_zero (k)(x:V k):dot k (fun _=>false) x=0 := by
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

theorem mul_dot (k:Nat)(h:Nat→Bool)(x:V k)(i:Nat)(hi:i<2^k) :
   coeff k (mul k (tbit k h) x) i=dot k (rwgt h i) x := by
  induction k generalizing i h with
  | zero=>have e:i=0:=by simpa using hi
          subst i
          cases e:h 0 <;> simp [tbit,tab,mul,coeff,dot,rwgt,bit,e]
  | succ k ih=>
    have q:i/2<2^k := by rw [Nat.pow_succ] at hi;omega
    have e:i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
    rcases e with e|e
    · conv => lhs;arg 3;rw [e]
      conv => rhs;arg 2;arg 2;rw [e]
      simp only [coeff0,mul,tbit_succ,ih _ _ _ q,dot,row00,row01,dot_zero,Int.add_zero]
    · conv => lhs;arg 3;rw [e]
      conv => rhs;arg 2;arg 2;rw [e]
      simp only [coeff1,mul,tbit_succ,coeff_add,ih _ _ _ q,dot,row10,row11]


theorem tab_coeff (k)(x:V k) : tab k (coeff k x)=x := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [tab,coeff0,coeff1,ih]
theorem tab_congr (k)(f g:Nat→Int)(h:∀j,j<2^k→f j=g j) : tab k f=tab k g := by
 induction k generalizing f g with
 | zero=>exact h 0 (by decide)
 | succ k ih=>
   simp only [tab];congr 1
   · apply ih;intro i hi;apply h;rw [Nat.pow_succ];omega
   · apply ih;intro i hi;apply h;rw [Nat.pow_succ];omega
theorem sum_split (n:Nat)(f:Nat→Int) :
 sumI (2*n) f=sumI n (fun i=>f (2*i))+sumI n (fun i=>f (2*i+1)) := by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [show 2*(n+1)=2*n+1+1 by omega,sumI,sumI,ih];simp only [sumI];omega

theorem sum_dot (k)(h:Nat→Bool)(x:V k) :
 sumI (2^k) (fun j=>if h j then coeff k x j else 0)=dot k h x := by
 induction k generalizing h with
 | zero=>simp [sumI,coeff,dot]
 | succ k ih=>rw [Nat.pow_succ,Nat.mul_comm,sum_split]
              simp only [coeff0,coeff1,ih,dot]

def reflected (k)(x:V k) : V k := tab k (fun i=>action k (coeff k x) (rev k i))
theorem reflected_mul (k)(x:V k) : reflected k x=mul k (tbit k (hweight k)) x := by
 calc reflected k x=tab k (coeff k (mul k (tbit k (hweight k)) x)) := by
        apply tab_congr;intro i hi
        rw [mul_dot _ _ _ _ hi,action,sum_dot]
        apply dot_congr;intro b hb;exact (rwgt_entry _ _ _ hi hb).symm
      _ = _ := tab_coeff _ _

end AltDefect.Integral
