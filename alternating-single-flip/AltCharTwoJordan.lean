import AltCharTwoCount
namespace AltDefect.CharTwo
open AltDefect.Matrix

/-- Form the literal matrix product in F₂ and reverse its output rows. -/
def reflected (k)(x:V k) : V k := tab k (fun i=>boolMatrix k x (rev k i))
theorem tab_coeff (k)(x:V k) : tab k (coeff k x)=x := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [tab,coeff0,coeff1,ih];rfl
theorem tab_congr (k)(f g:Nat→Bool)(h:∀j,j<2^k→f j=g j) : tab k f=tab k g := by
 induction k generalizing f g with
 | zero=>exact h 0 (by decide)
 | succ k ih=>
   simp only [tab];congr 1
   · apply ih;intro i hi;apply h;rw [Nat.pow_succ];omega
   · apply ih;intro i hi;apply h;rw [Nat.pow_succ];omega

theorem reflected_mul (k)(x:V k) : reflected k x=mul k (tab k (hweight k)) x := by
 calc reflected k x=tab k (coeff k (mul k (tab k (hweight k)) x)) :=
        tab_congr _ _ _ (fun j hj=>(matrix_layer _ _ _ hj).symm)
      _ = _ := tab_coeff _ _

theorem even_reflected_involution (d)(x:V (2*d)) :
   reflected _ (reflected _ x)=x := by
 let k:=2*d
 have c:constant k (tab k (hweight k))=true := by rw [const_tab];simp [k,hweight,mod_even]
 rw [reflected_mul,reflected_mul,←mul_assoc,square,c,if_pos rfl,mul_comm,mul_one]

def frame (k)(a b:V k)(p:V (k+1)) : V (k+1) :=
 (add k p.1 (mul k a p.2),mul k b p.2)
def unframe (k)(a b:V k)(p:V (k+1)) : V (k+1) :=
 (add k p.1 (mul k a (mul k b p.2)),mul k b p.2)
def shift (k)(p:V (k+1)) : V (k+1) := (zero k,p.1)
theorem foldtwice (k)(b y:V k)(cb:constant k b=true) : mul k b (mul k b y)=y := by
 rw [←mul_assoc,square,cb,if_pos rfl,mul_comm,mul_one]
theorem cancel_after (k)(a b:V k) : add k (add k a b) b=a := by
 rw [add_assoc,add_self,add_zero]
theorem frame_inverse (k)(a b:V k)(cb:constant k b=true)(p:V (k+1)) :
  unframe k a b (frame k a b p)=p ∧ frame k a b (unframe k a b p)=p := by
 cases p
 constructor <;> simp [frame,unframe,foldtwice k b _ cb,cancel_after]
theorem frame_add (k)(a b:V k)(p q:V (k+1)) :
   frame k a b (add (k+1) p q)=add (k+1) (frame k a b p) (frame k a b q) := by
 simp only [frame,add,mul_add]
 simp only [add_assoc,add_left_comm,add_comm]
theorem normalized_shift (k)(a b:V k)(ca:constant k a=false)(p:V (k+1)) :
   mul (k+1) ((a,b):V (k+1)) (frame k a b p)=frame k a b (shift k p) := by
 have nil (z:V k):mul k a (mul k a z)=zero k := by
   rw [←mul_assoc,square,ca,if_neg (by decide),mul_comm,mul_zero]
 have sw (z:V k) : mul k b (mul k a z)=mul k a (mul k b z) := by
   rw [←mul_assoc,mul_comm k b a,mul_assoc]
 simp only [frame,shift,mul,mul_add,nil,add_zero,sw,cancel_after]
 rw [add_comm k (zero k),add_zero]

theorem odd_reflected_jordan (d)(p:V (2*d+1)) :
  reflected (2*d+1) (frame (2*d) (u d) (v d) p)=
    frame (2*d) (u d) (v d) (shift (2*d) p) ∧
  unframe (2*d) (u d) (v d) (frame (2*d) (u d) (v d) p)=p ∧
  frame (2*d) (u d) (v d) (unframe (2*d) (u d) (v d) p)=p := by
 have m:(2^(2*d+1))%3=2 := by rw [Nat.pow_succ,Nat.mul_mod,mod_even]
 have pos:=Nat.two_pow_pos (2*d+1)
 have cu:constant _ (u d)=false := by simp [u,const_tab,hweight,m]
 have cv:constant _ (v d)=true := by simp [v,const_tab,hweight,show (2^(2*d+1)-1)%3≠2 by omega]
 constructor
 · rw [reflected_mul];exact normalized_shift (2*d) _ _ cu p
 · exact frame_inverse (2*d) _ _ cv p

theorem const_add (k)(x y:V k) : constant k (add k x y)=Bool.xor (constant k x) (constant k y) := by
 induction k with
 | zero=>rfl
 | succ k ih=>exact ih x.1 y.1
theorem const_one (k:Nat) : constant k (one k)=true := by
 induction k with
 | zero=>rfl
 | succ k ih=>exact ih

theorem unipotent_shift (k)(a b:V k)(ca:constant k a=true)(p:V (k+1)) :
 let n:=add k a (one k)
 mul (k+1) ((a,b):V (k+1)) (frame k n b p)=frame k n b (add (k+1) (shift k p) p) := by
 let n:=add k a (one k)
 change mul (k+1) ((a,b):V (k+1)) (frame k n b p)=_
 have cn:constant k n=false := by simp [n,const_add,ca,const_one]
 have hs:add (k+1) ((n,b):V (k+1)) (one (k+1))=(a,b) := by
   simp [n,one,add,cancel_after,add_zero]
 calc mul (k+1) ((a,b):V (k+1)) (frame k n b p)=
          mul (k+1) (add (k+1) ((n,b):V (k+1)) (one (k+1))) (frame k n b p) := by rw [hs]
      _ = _ := by rw [add_mul,mul_comm (k+1) (one _),mul_one,normalized_shift k _ _ cn,frame_add]

def loEven (d:Nat) : V (2*d+1) := tab _ (fun j=>hweight (2*d+1+1) (2*j))
def hiEven (d:Nat) : V (2*d+1) := tab _ (fun j=>hweight (2*d+1+1) (2*j+1))
def normalEven (d:Nat) := add _ (loEven d) (one _)
theorem even_reflected_jordan (d)(p:V (2*d+1+1)) :
 let k:=2*d+1
 let a:=normalEven d
 let b:=hiEven d
 reflected (k+1) (frame k a b p)=frame k a b (add (k+1) (shift k p) p) ∧
 unframe k a b (frame k a b p)=p ∧ frame k a b (unframe k a b p)=p := by
 have m:(2^(2*d+1+1))%3=1 := by rw [show 2*d+1+1=2*(d+1) by omega,mod_even]
 have pos:=Nat.two_pow_pos (2*d+1+1)
 have ca:constant _ (loEven d)=true := by simp [loEven,const_tab,hweight,m]
 have cb:constant _ (hiEven d)=true := by simp [hiEven,const_tab,hweight,show (2^(2*d+1+1)-1)%3≠2 by omega]
 constructor
 · rw [reflected_mul];exact unipotent_shift (2*d+1) (loEven d) (hiEven d) ca p
 · exact frame_inverse (2*d+1) _ _ cb p

@[simp] theorem base_matrix (x:V 0) : reflected 0 x=x := by
 rw [reflected_mul];cases x <;> rfl

#print axioms even_reflected_jordan
#print axioms even_reflected_involution
#print axioms odd_reflected_jordan
end AltDefect.CharTwo
