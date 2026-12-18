import AltBallot
namespace AltDefect.Integral
namespace RationalRank
inductive Shape | none | line | pair (a b:Shape)
@[reducible] def Free : Shape→Type | .none=>Unit | .line=>Int | .pair a b=>Free a×Free b
def width : Shape→Nat | .none=>0 | .line=>1 | .pair a b=>width a+width b
def shape : Nat→Nat→Shape
 | _,0=>.none
 | 0,_+1=>.line
 | k+1,j+1=>.pair (shape k j) (shape k (j+2))
theorem width_paths (k j:Nat) : width (shape k j)=Ballot.paths k j := by
 induction k generalizing j with
 | zero=>cases j <;> rfl
 | succ k ih=>cases j with
   | zero=>rfl
   | succ j=>simp [shape,width,Ballot.paths,ih]

def scale : (s:Shape)→Int→Free s→Free s
 | .none,_,_=>()
 | .line,c,x=>c*x
 | .pair a b,c,p=>(scale a c p.1,scale b c p.2)
def plus : (s:Shape)→Free s→Free s→Free s
 | .none,_,_=>()
 | .line,x,y=>x+y
 | .pair a b,x,y=>(plus a x.1 y.1,plus b x.2 y.2)
theorem scale2 (s)(a b:Int)(x:Free s) : scale s a (scale s b x)=scale s (a*b) x := by
 induction s with
 | none=>rfl
 | line=>exact (Int.mul_assoc _ _ _).symm
 | pair s t ih ih'=>simp [scale,ih,ih']

/-- Strictly positive common denominator of rational inverse. No division occurs in the program. -/
def den : Nat→Nat→Nat
 | _,0=>1
 | 0,_+1=>1
 | k+1,j+1=>(j+1)*(den k j*den k (j+2))
theorem den_pos (k j:Nat) : 0<den k j := by
 induction k generalizing j with
 | zero=>cases j <;> simp [den]
 | succ k ih=>cases j with
   | zero=>simp [den]
   | succ j=>exact Nat.mul_pos (by omega) (Nat.mul_pos (ih _) (ih _))
theorem den_int (k j:Nat) :
 ((den (k+1) (j+1):Nat):Int)=((j:Int)+1)*((den k j:Int)*(den k (j+2):Int)) := by
 simp [den]

def pack : (k j:Nat)→V k→Free (shape k j)
 | 0,0,_=>()
 | _+1,0,_=>()
 | 0,_+1,x=>x
 | k+1,j+1,x=>
   let p:=KF k j x
   (pack k j p.1,pack k (j+2) p.2)
def unpack : (k j:Nat)→Free (shape k j)→V k
 | k,0,_=>zero k
 | 0,_+1,x=>x
 | k+1,j+1,t=>KG k j (smul k (den k (j+2):Int) (unpack k j t.1),
                          smul k (den k j:Int) (unpack k (j+2) t.2))

theorem kf_scale (k j:Nat)(r:Int)(x:V (k+1)) :
 KF k j (smul (k+1) r x)=smul (k+1) r (KF k j x) := by
 simp only [KF,smul,up_smul,scale_add,scale_scale,Int.mul_comm r]
theorem kg_scale (k j:Nat)(r:Int)(x:V (k+1)) :
 KG k j (smul (k+1) r x)=smul (k+1) r (KG k j x) := by
 simp only [KG,smul,up_smul,scale_add,scale_scale,Int.mul_comm r]
theorem kf_add (k j:Nat)(x y:V (k+1)) :
 KF k j (add (k+1) x y)=add (k+1) (KF k j x) (KF k j y) := by
 simp only [KF,add,up_add,scale_add]
 simp only [add_assoc,add_comm,add_left_comm]
theorem pack_scale (k j:Nat)(r:Int)(x:V k) : pack k j (smul k r x)=scale (shape k j) r (pack k j x) := by
 induction k generalizing j with
 | zero=>cases j <;> rfl
 | succ k ih=>cases j with
   | zero=>rfl
   | succ j=>simp only [pack,kf_scale];simp only [shape,scale,smul,ih]
theorem pack_add (k j:Nat)(x y:V k) : pack k j (add k x y)=plus (shape k j) (pack k j x) (pack k j y) := by
 induction k generalizing j with
 | zero=>cases j <;>rfl
 | succ k ih=>cases j with
   | zero=>rfl
   | succ j=>simp only [pack,kf_add];simp only [shape,plus,add,ih]

theorem unpack_valid (k j:Nat)(t:Free (shape k j)): pw k j (unpack k j t)=zero _ := by
 induction k generalizing j with
 | zero=>cases j with
   | zero=>rfl
   | succ j=>rfl
 | succ k ih=>cases j with
   | zero=>rfl
   | succ j=>apply KG_valid
             · rw [pw_smul,ih,smul_zero_vec]
             · rw [pw_smul,ih,smul_zero_vec]

theorem unpack_pack (k j:Nat)(x:V k)(hx:pw k j x=zero _) :
 unpack k j (pack k j x)=smul k (den k j:Int) x := by
 induction k generalizing j with
 | zero=>cases j with
   | zero=>change x=0 at hx;rw [hx];rfl
   | succ j=>change x=1*x;exact (Int.one_mul _).symm
 | succ k ih=>cases j with
   | zero=>change x=zero _ at hx;rw [hx];change zero _=smul _ 1 _;rw [scale_one]
   | succ j=>
     have h:=(KF_valid k j x hx)
     simp only [pack,unpack,ih _ _ h.1,ih _ _ h.2,scale_scale]
     let c: Int := (den k j:Int)*(den k (j+2):Int)
     rw [Int.mul_comm (den k (j+2):Int) (den k j:Int)]
     change KG k j (smul (k+1) c (KF k j x))=_
     rw [kg_scale,(KF_KG k j x).2,scale_scale,den_int,Int.mul_comm c]

theorem pack_unpack (k j:Nat)(t:Free (shape k j)) :
 pack k j (unpack k j t)=scale (shape k j) (den k j:Int) t := by
 induction k generalizing j with
 | zero=>cases j with
   | zero=>rfl
   | succ j=>exact (Int.one_mul (show Int from t)).symm
 | succ k ih=>cases j with
   | zero=>rfl
   | succ j=>
     simp only [pack,unpack,(KF_KG _ _ _).1,smul,pack_scale,ih,scale2,den_int,shape,scale]
     rw [Int.mul_comm (den k (j+2):Int) (den k j:Int)]

#print axioms unpack_pack
#print axioms pack_unpack
end RationalRank
end AltDefect.Integral
