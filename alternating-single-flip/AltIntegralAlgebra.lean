import AltCharTwoJordan
namespace AltDefect.Integral
open AltDefect.Matrix AltDefect.Columns

/-- Integer coefficient arrays in the square-zero commutative algebra (not mod 2). -/
@[reducible] def V : Nat→Type
  | 0=>Int
  | n+1=>V n × V n
def zero : (k:Nat)→V k
  | 0=>0
  | k+1=>(zero k,zero k)
def one : (k:Nat)→V k
  | 0=>1
  | k+1=>(one k,zero k)
def add : (k:Nat)→V k→V k→V k
  | 0,x,y=>x+y
  | k+1,x,y=>(add k x.1 y.1,add k x.2 y.2)
def mul : (k:Nat)→V k→V k→V k
  | 0,x,y=>x*y
  | k+1,x,y=>(mul k x.1 y.1,add k (mul k x.2 y.1) (mul k x.1 y.2))
def constant : (k:Nat)→V k→Int
  | 0,x=>x
  | k+1,x=>constant k x.1

theorem add_comm (k)(x y:V k) : add k x y=add k y x := by
  induction k with
  | zero=>exact Int.add_comm _ _
  | succ k ih=>simp only [add,ih x.1 y.1,ih x.2 y.2]
theorem add_assoc (k)(x y z:V k) : add k (add k x y) z=add k x (add k y z) := by
  induction k with
  | zero=>exact Int.add_assoc _ _ _
  | succ k ih=>simp only [add,ih]
theorem add_left_comm (k)(x y z:V k) : add k x (add k y z)=add k y (add k x z) := by
  rw [←add_assoc,add_comm k x y,add_assoc]
theorem add_zero (k)(x:V k) : add k x (zero k)=x := by
  induction k with
  | zero=>exact Int.add_zero _
  | succ k ih=>cases x; simp [add,zero,ih]
theorem mul_comm (k)(x y:V k) : mul k x y=mul k y x := by
  induction k with
  | zero=>exact Int.mul_comm _ _
  | succ k ih=>simp only [mul,ih x.1 y.1,ih x.1 y.2,ih x.2 y.1,add_comm k (mul k y.1 x.2)]
theorem mul_zero (k)(x:V k) : mul k x (zero k)=zero k := by
  induction k with
  | zero=>simp [mul,zero]
  | succ k ih=>simp [zero,mul,ih,add_zero]
theorem mul_one (k)(x:V k) : mul k x (one k)=x := by
  induction k with
  | zero=>simp [mul,one]
  | succ k ih=>cases x; simp [one,mul,ih,mul_zero,add_zero]
theorem mul_add (k)(x y z:V k) : mul k x (add k y z)=add k (mul k x y) (mul k x z) := by
  induction k with
  | zero=>exact Int.mul_add _ _ _
  | succ k ih=>simp only [mul,add,ih];congr 1
               simp only [add_assoc,add_left_comm,add_comm]
theorem add_mul (k)(x y z:V k) : mul k (add k x y) z=add k (mul k x z) (mul k y z) := by
  rw [mul_comm,mul_add,mul_comm k z x,mul_comm k z y]
theorem mul_assoc (k)(x y z:V k) : mul k (mul k x y) z=mul k x (mul k y z) := by
  induction k with
  | zero=>exact Int.mul_assoc _ _ _
  | succ k ih=>simp only [mul,add_mul,mul_add,ih,add_assoc]
def smul : (k:Nat)→Int→V k→V k
  | 0,q,x=>q*x
  | k+1,q,x=>(smul k q x.1,smul k q x.2)
theorem scale_add (k)(c:Int)(x y:V k) : smul k c (add k x y)=add k (smul k c x) (smul k c y) := by
 induction k with
 | zero=>exact Int.mul_add _ _ _
 | succ k ih=>simp only [smul,add,ih]
theorem sum_scale (k)(a b:Int)(x:V k) : smul k (a+b) x=add k (smul k a x) (smul k b x) := by
 induction k with
 | zero=>exact Int.add_mul _ _ _
 | succ k ih=>simp only [smul,add,ih]
theorem scale_scale (k)(a b:Int)(x:V k) : smul k a (smul k b x)=smul k (a*b) x := by
 induction k with
 | zero=>exact (Int.mul_assoc _ _ _).symm
 | succ k ih=>simp only [smul,ih]
theorem scale_one (k)(x:V k) : smul k 1 x=x := by
 induction k with
 | zero=>exact Int.one_mul _
 | succ k ih=>cases x;simp only [smul,ih]
theorem scale_zero (k)(x:V k) : smul k 0 x=zero k := by
 induction k with
 | zero=>exact Int.zero_mul _
 | succ k ih=>simp only [smul,zero,ih]
theorem scale_mul (k)(q:Int)(x y:V k) : smul k q (mul k x y)=mul k x (smul k q y) := by
 induction k with
 | zero=>exact Int.mul_left_comm _ _ _
 | succ k ih=>simp only [smul,mul,scale_add,ih]
theorem cancel (k)(x:V k) : add k x (smul k (-1) x)=zero k := by
 rw [←scale_one k x];rw [scale_scale,←sum_scale];simp [scale_zero]
theorem zero_add (k)(x:V k) : add k (zero k) x=x := by rw [add_comm,add_zero]
theorem one_mul (k)(x:V k) : mul k (one k) x=x := by rw [mul_comm,mul_one]
theorem zero_mul (k)(x:V k) : mul k (zero k) x=zero k := by rw [mul_comm,mul_zero]
theorem negmul (k)(x y:V k) : mul k (smul k (-1) x) y=smul k (-1) (mul k x y) := by
 rw [mul_comm,←scale_mul,mul_comm k y x]

/-- Reciprocal for coefficient arrays of constant 1 (integral, not rational). -/
def inv : (k:Nat)→V k→V k
 | 0,_=>1
 | k+1,x=>let q:=inv k x.1; (q,smul k (-1) (mul k q (mul k q x.2)))
theorem unit_inv (k)(z:V k)(h:constant k z=1) : mul k z (inv k z)=one k := by
 induction k with
 | zero=>change z*1=1;simpa [constant] using h
 | succ k ih=>
   have hu:=ih z.1 h
   change (mul k z.1 (inv k z.1),
      add k (mul k z.2 (inv k z.1)) (mul k z.1 (smul k (-1) (mul k (inv k z.1) (mul k (inv k z.1) z.2)))))=_
   rw [←scale_mul,←mul_assoc k z.1,hu,one_mul,mul_comm k z.2 (inv k z.1),cancel]
   rfl

end AltDefect.Integral
