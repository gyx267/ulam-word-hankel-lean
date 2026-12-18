import AltIntegralRankCertificate
namespace AltDefect.Integral.RationalRank
open AltDefect.Matrix

theorem kg_add (k j:Nat)(x y:V (k+1)) :
 KG k j (add (k+1) x y)=add (k+1) (KG k j x) (KG k j y) := by
 simp only [KG,add,up_add,scale_add]
 simp only [add_assoc,add_comm,add_left_comm]
theorem unpack_add (k j:Nat)(x y:Free (shape k j)) :
 unpack k j (plus _ x y)=add k (unpack k j x) (unpack k j y) := by
 induction k generalizing j with
 | zero=>cases j <;> rfl
 | succ k ih=>cases j with
   | zero=>change zero _=add _ (zero _) (zero _);rw [add_zero]
   | succ j=>
     simp only [unpack,shape,plus,ih,scale_add]
     rw [←kg_add];rfl
theorem unpack_smul (k j:Nat)(r:Int)(x:Free (shape k j)) :
 unpack k j (scale _ r x)=smul k r (unpack k j x) := by
 induction k generalizing j with
 | zero=>cases j with
   | zero=>exact (Int.mul_zero _).symm
   | succ j=>rfl
 | succ k ih=>cases j with
   | zero=>exact (smul_zero_vec _ _).symm
   | succ j=>
     simp only [unpack,shape,scale,ih]
     rw [←kg_scale]
     simp only [smul,scale_scale,Int.mul_comm r]
theorem fromFree_add (d)(x y:Free (shape (2*d+1) 1)) :
 fromFree d (plus _ x y)=add _ (fromFree d x) (fromFree d y) := by simp only [fromFree,unpack_add,fwd_add]
theorem fromFree_smul (d)(x:Free (shape (2*d+1) 1))(r:Int) :
 fromFree d (scale _ r x)=smul _ r (fromFree d x) := by simp only [fromFree,unpack_smul,fwd_smul]

/-- Every rational coordinate array uses one positive common denominator. -/
structure Frac (A:Type) where
 num:A
 denom:Nat
 positive:0<denom
def Rel {A:Type}(act:Int→A→A)(x y:Frac A) : Prop :=
 act (y.denom:Int) x.num=act (x.denom:Int) y.num

def fractionSetoid {A:Type}(act:Int→A→A)
 (sw:∀(a b:Int)(x:A),act a (act b x)=act b (act a x))
 (can:∀(a:Int),a≠0→∀(x y:A),act a x=act a y→x=y) : Setoid (Frac A) where
 r:=Rel act
 iseqv:={
  refl:=fun _=>rfl
  symm:=fun h=>h.symm
  trans:=by
   intro x y z h g
   apply can (y.denom:Int) (by have:=y.positive;omega)
   calc act _ (act _ _) = act (z.denom:Int) (act (y.denom:Int) x.num) := sw _ _ _
        _ = act _ (act (x.denom:Int) y.num) := congrArg _ h
        _ = act _ (act (z.denom:Int) y.num) := sw _ _ _
        _ = act _ (act (y.denom:Int) z.num) := congrArg _ g
        _ = _ := sw _ _ _ }

theorem smul_cancel (k)(c:Int)(h:c≠0)(x y:V k)(g:smul k c x=smul k c y) : x=y := by
 induction k with
 | zero=>exact Int.eq_of_mul_eq_mul_left h g
 | succ k ih=>apply Prod.ext
              · exact ih _ _ (congrArg Prod.fst g)
              · exact ih _ _ (congrArg Prod.snd g)
theorem scale_cancel (s)(c:Int)(h:c≠0)(x y:Free s)(g:scale s c x=scale s c y) : x=y := by
 induction s with
 | none=>rfl
 | line=>exact Int.eq_of_mul_eq_mul_left h g
 | pair a b ih ih'=>apply Prod.ext
                    · exact ih _ _ (congrArg Prod.fst g)
                    · exact ih' _ _ (congrArg Prod.snd g)
def vset (k:Nat) := fractionSetoid (smul k)
 (by intro a b x;simp only [scale_scale,Int.mul_comm a]) (smul_cancel k)
def tset (s:Shape) := fractionSetoid (scale s)
 (by intro a b x;simp only [scale2,Int.mul_comm a]) (scale_cancel s)
def KRep (d:Nat) := {x:Frac (V (2*d+1)) // ∀a,a<2^(2*d+1)→action (2*d+1) (coeff _ x.num) a=0}
def kset (d:Nat) : Setoid (KRep d) where
 r x y:=(vset _).r x.val y.val
 iseqv:={refl:=fun x=>(vset _).iseqv.refl x.val,
         symm:=fun h=>(vset _).iseqv.symm h,trans:=fun h g=>(vset _).iseqv.trans h g}
def Kern (d:Nat):=Quotient (kset d)
def Coords (s:Shape):=Quotient (tset s)

def first (d:Nat)(x:KRep d) : Frac (Free (shape (2*d+1) 1)) :=
 ⟨toFree d x.val.num,x.val.denom,x.val.positive⟩
def second (d:Nat)(t:Frac (Free (shape (2*d+1) 1))) : KRep d :=
 ⟨⟨fromFree d t.num,den (2*d+1) 1*t.denom,Nat.mul_pos (den_pos _ _) t.positive⟩,
   (odd_literal_rational_kernel_certificate d).2.2.1 _⟩

theorem first_rel (d:Nat)(x y:KRep d)(h:(kset d).r x y) :
 (tset _).r (first d x) (first d y) := by
 change smul _ _ _=smul _ _ _ at h
 change scale _ _ (toFree d _)=scale _ _ (toFree d _)
 rw [←toFree_smul,←toFree_smul];exact congrArg (toFree d) h

theorem second_rel (d:Nat)(x y:Frac (Free (shape (2*d+1) 1)))(h:(tset _).r x y) :
 (kset d).r (second d x) (second d y) := by
 change scale _ _ _=scale _ _ _ at h
 change smul _ ((den _ _* y.denom:Nat):Int) (fromFree d x.num)=
        smul _ ((den _ _* x.denom:Nat):Int) (fromFree d y.num)
 rw [Int.natCast_mul,Int.natCast_mul,←scale_scale,←scale_scale]
 rw [←fromFree_smul d x.num,←fromFree_smul d y.num,h]

def toCoordinates (d:Nat) : Kern d→Coords (shape (2*d+1) 1) :=
 Quotient.lift (fun x=>Quotient.mk _ (first d x)) (fun x y h=>Quotient.sound (first_rel d x y h))
def ofCoordinates (d:Nat) : Coords (shape (2*d+1) 1)→Kern d :=
 Quotient.lift (fun x=>Quotient.mk _ (second d x)) (fun x y h=>Quotient.sound (second_rel d x y h))

theorem odd_literal_rational_kernel (d:Nat) :
 width (shape (2*d+1) 1)=Ballot.choose (2*d+1) d ∧
 (∀x:Kern d, ofCoordinates d (toCoordinates d x)=x) ∧
 (∀t:Coords (shape (2*d+1) 1),toCoordinates d (ofCoordinates d t)=t) := by
 constructor
 · rw [width_paths,Ballot.paths_one,show (2*d+1)/2=d by omega]
 constructor
 · intro x;refine Quotient.inductionOn x ?_;intro x
   apply Quotient.sound
   change smul _ (x.val.denom:Int) (fromFree d (toFree d x.val.num))=
     smul _ ((den _ _*x.val.denom:Nat):Int) x.val.num
   rw [(odd_literal_rational_kernel_certificate d).2.2.2.1 _ x.property,scale_scale,Int.natCast_mul,Int.mul_comm]
 · intro t;refine Quotient.inductionOn t ?_;intro t
   apply Quotient.sound
   change scale _ (t.denom:Int) (toFree d (fromFree d t.num))=
      scale _ ((den _ _*t.denom:Nat):Int) t.num
   rw [(odd_literal_rational_kernel_certificate d).2.2.2.2,scale2,Int.natCast_mul,Int.mul_comm]

/-- Rational addition and rational scalar operations before quotient, in a common denominator. -/
def fracPlus {A:Type}(ad:A→A→A)(sc:Int→A→A)(x y:Frac A) : Frac A :=
 ⟨ad (sc (y.denom:Int) x.num) (sc (x.denom:Int) y.num),
   x.denom*y.denom,Nat.mul_pos x.positive y.positive⟩
def fracScale {A:Type}(sc:Int→A→A)(q:Frac Int)(x:Frac A): Frac A :=
 ⟨sc q.num x.num,q.denom*x.denom,Nat.mul_pos q.positive x.positive⟩
def ambientFirst (d)(x:Frac (V (2*d+1))):Frac (Free (shape (2*d+1) 1)) :=
 ⟨toFree d x.num,x.denom,x.positive⟩
theorem first_is_restriction (d)(x:KRep d) : first d x=ambientFirst d x.val := rfl
theorem rational_coordinate_add (d)(x y:Frac (V (2*d+1))) :
 ambientFirst d (fracPlus (add _) (smul _) x y)=
    fracPlus (plus _) (scale _) (ambientFirst d x) (ambientFirst d y) := by
 simp only [ambientFirst,fracPlus,toFree_add,toFree_smul]
theorem rational_coordinate_scale (d)(q:Frac Int)(x:Frac (V (2*d+1))) :
 ambientFirst d (fracScale (smul _) q x)=fracScale (scale _) q (ambientFirst d x) := by
 simp only [ambientFirst,fracScale,toFree_smul]

#print axioms rational_coordinate_add
#print axioms rational_coordinate_scale
#print axioms odd_literal_rational_kernel
end AltDefect.Integral.RationalRank
