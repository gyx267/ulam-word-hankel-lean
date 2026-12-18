import AltMatrix
namespace AltDefect.CharTwo
open AltDefect.Matrix AltDefect.Columns

/-- Binary coefficient arrays in Z/2[x_i]/(x_i^2). Left/right split is the low bit. -/
def V : Nat→Type
  | 0=>Bool
  | n+1=>V n × V n
def zero : (k:Nat)→V k
  | 0=>false
  | k+1=>(zero k,zero k)
def one : (k:Nat)→V k
  | 0=>true
  | k+1=>(one k,zero k)
def add : (k:Nat)→V k→V k→V k
  | 0,x,y=>Bool.xor x y
  | k+1,x,y=>(add k x.1 y.1,add k x.2 y.2)
def mul : (k:Nat)→V k→V k→V k
  | 0,x,y=>x&&y
  | k+1,x,y=>(mul k x.1 y.1,add k (mul k x.2 y.1) (mul k x.1 y.2))
def constant : (k:Nat)→V k→Bool
  | 0,x=>x
  | k+1,x=>constant k x.1

theorem add_comm (k)(x y:V k) : add k x y=add k y x := by
  induction k with
  | zero=>exact Bool.xor_comm _ _
  | succ k ih=>simp only [add,ih x.1 y.1,ih x.2 y.2]
theorem add_assoc (k)(x y z:V k) : add k (add k x y) z=add k x (add k y z) := by
  induction k with
  | zero=>cases x <;> cases y <;> cases z <;> rfl
  | succ k ih=>simp only [add,ih]
theorem add_left_comm (k)(x y z:V k) : add k x (add k y z)=add k y (add k x z) := by
  rw [←add_assoc,add_comm k x y,add_assoc]
theorem add_zero (k)(x:V k) : add k x (zero k)=x := by
  induction k with
  | zero=>cases x <;> rfl
  | succ k ih=>cases x; simp [add,zero,ih]
theorem add_self (k)(x:V k) : add k x x=zero k := by
  induction k with
  | zero=>cases x <;> rfl
  | succ k ih=>cases x; simp [add,zero,ih]
theorem mul_comm (k)(x y:V k) : mul k x y=mul k y x := by
  induction k with
  | zero=>exact Bool.and_comm _ _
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
  | zero=>cases x <;> cases y <;> cases z <;> rfl
  | succ k ih=>simp only [mul,add,ih];congr 1
               simp only [add_assoc,add_left_comm,add_comm]
theorem add_mul (k)(x y z:V k) : mul k (add k x y) z=add k (mul k x z) (mul k y z) := by
  rw [mul_comm,mul_add,mul_comm k z x,mul_comm k z y]
theorem mul_assoc (k)(x y z:V k) : mul k (mul k x y) z=mul k x (mul k y z) := by
  induction k with
  | zero=>cases x <;> cases y <;> cases z <;> rfl
  | succ k ih=>simp only [mul,add_mul,mul_add,ih,add_assoc]
theorem square (k)(x:V k) :
   mul k x x=if constant k x then one k else zero k := by
  induction k with
  | zero=>cases x <;> rfl
  | succ k ih=>
    change (mul k x.1 x.1,add k (mul k x.2 x.1) (mul k x.1 x.2))=_
    rw [mul_comm k x.2 x.1,add_self,ih]
    simp only [constant,one,zero]
    cases constant k x.1 <;> rfl

/-- Coefficient projection onto the second half parametrizes the kernel. -/
theorem kernel_graph (k)(u v:V k)(hu:constant k u=false)(hv:constant k v=true)
    (x y:V k) : mul (k+1) ((u,v):V (k+1)) ((x,y):V (k+1))=zero (k+1) ↔
        x=mul k v (mul k u y) := by
  change (mul k u x, add k (mul k v x) (mul k u y))=(zero k,zero k) ↔ _
  have vu : mul k v v=one k := by rw [square,hv];rfl
  have uu : mul k u u=zero k := by rw [square,hu];rfl
  have zv (w:V k) : mul k (zero k) w=zero k:=by rw [mul_comm,mul_zero]
  have ov (w:V k) : mul k (one k) w=w:=by rw [mul_comm,mul_one]
  constructor
  · intro h
    have e:=congrArg Prod.snd h
    change add k (mul k v x) (mul k u y)=zero k at e
    have e':=congrArg (fun t=>add k (mul k v x) t) e
    simp only [←add_assoc,add_self,add_comm k (zero k),add_zero] at e'
    have ee:=congrArg (fun t=>mul k v t) e'
    simp only [←mul_assoc,vu,ov] at ee
    simpa only [mul_assoc] using ee.symm
  · rintro rfl
    simp only [←mul_assoc,vu,ov,add_self]
    have e: mul k (mul k u v) u=zero k := by rw [mul_comm k u v,mul_assoc,uu,mul_zero]
    rw [e,zv]

end AltDefect.CharTwo
