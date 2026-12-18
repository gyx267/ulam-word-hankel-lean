import AltIntegralNormal
namespace AltDefect.Integral

theorem smul_zero_vec (k)(r:Int) : smul k r (zero k)=zero k := by
 induction k with
 | zero=>exact Int.mul_zero _
 | succ k ih=>simp [smul,zero,ih]
theorem up_zero (k:Nat) : up k (zero k)=zero k := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp [up,zero,ih,add_zero]
theorem up_add (k)(x y:V k) : up k (add k x y)=add k (up k x) (up k y) := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [up,add,ih];simp only [add_assoc,add_left_comm,add_comm]
theorem up_smul (k)(r:Int)(x:V k) : up k (smul k r x)=smul k r (up k x) := by
 induction k with
 | zero=>exact (Int.mul_zero _).symm
 | succ k ih=>simp only [up,smul,ih,scale_add]

def pw (k:Nat) : Nat→V k→V k
 | 0,x=>x
 | j+1,x=>up k (pw k j x)
theorem pw_zero (k j:Nat) : pw k j (zero k)=zero k := by
 induction j with
 | zero=>rfl
 | succ j ih=>simp [pw,ih,up_zero]
theorem pw_add (k j)(x y:V k) : pw k j (add k x y)=add k (pw k j x) (pw k j y) := by
 induction j with
 | zero=>rfl
 | succ j ih=>simp [pw,ih,up_add]
theorem pw_smul (k j)(r:Int)(x:V k) : pw k j (smul k r x)=smul k r (pw k j x) := by
 induction j with
 | zero=>rfl
 | succ j ih=>simp [pw,ih,up_smul]
theorem pw_up (k j)(x:V k) : pw k j (up k x)=pw k (j+1) x := by
 induction j with
 | zero=>rfl
 | succ j ih=>exact congrArg (up k) ih

theorem pw_split (k j:Nat)(x y:V k) :
 pw (k+1) (j+1) (x,y)=
  (pw k (j+1) x,add k (smul k ((j: Int)+1) (pw k j x)) (pw k (j+1) y)) := by
 induction j with
 | zero=>simp [pw,up,scale_one]
 | succ j ih=>
   change up (k+1) (pw (k+1) (j+1) (x,y))=_
   rw [ih]
   simp only [up,up_add,up_smul]
   change (_,add k (pw k (j+1) x) (add k (smul k ((j:Int)+1) (pw k (j+1) x)) _))=_
   rw [←add_assoc]
   have e:add k (pw k (j+1) x) (smul k ((j:Int)+1) (pw k (j+1) x))=
         smul k (((j+1:Nat):Int)+1) (pw k (j+1) x) := by
     calc _ = add k (smul k 1 (pw k (j+1) x)) _ := by rw [scale_one]
          _ = _ := by rw [←sum_scale];congr 1;omega
   rw [e];rfl

def KF (k j:Nat)(z:V (k+1)) : V (k+1) :=
 (add k (smul k ((j:Int)+1) z.1) (up k z.2),z.2)
def KG (k j:Nat)(z:V (k+1)) : V (k+1) :=
 (add k z.1 (smul k (-1) (up k z.2)),smul k ((j:Int)+1) z.2)

theorem vanish_right (k)(x:V k)(h:add k (zero k) x=zero k):x=zero k := by
 simpa [zero_add] using h
theorem sub_cancel (k)(a b:V k) : add k (add k a b) (smul k (-1) b)=a := by
 rw [add_assoc,cancel,add_zero]
theorem neg_cancel (k)(a:V k) : add k (smul k (-1) a) a=zero k := by rw [add_comm,cancel]

theorem KF_valid (k j:Nat)(z:V (k+1))(h:pw (k+1) (j+1) z=zero _) :
 pw k j (KF k j z).1=zero _ ∧ pw k (j+2) (KF k j z).2=zero _ := by
 rcases z with ⟨x,y⟩
 rw [pw_split] at h
 have hx:=congrArg Prod.fst h
 have hy:=congrArg Prod.snd h
 change pw k (j+1) x=zero k at hx
 change add k (smul k ((j:Int)+1) (pw k j x)) (pw k (j+1) y)=zero k at hy
 constructor
 · simpa only [KF,pw_add,pw_smul,pw_up] using hy
 · have e:=congrArg (up k) hy
   change up k (add k _ _)=up k (zero k) at e
   rw [up_add,up_smul,up_zero] at e
   change add k (smul k _ (pw k (j+1) x)) (pw k (j+2) y)=zero k at e
   simpa only [hx,smul_zero_vec,zero_add] using e

theorem KG_valid (k j:Nat)(z:V (k+1))(hx:pw k j z.1=zero _)(hy:pw k (j+2) z.2=zero _) :
   pw (k+1) (j+1) (KG k j z)=zero _ := by
 rcases z with ⟨a,b⟩
 change pw k j a=zero k at hx
 change pw k (j+2) b=zero k at hy
 have hx₁:pw k (j+1) a=zero _ := by change up k (pw k j a)=_;rw [hx,up_zero]
 rw [KG,pw_split]
 simp only [pw_add,pw_smul,pw_up,hx,hx₁,hy,smul_zero_vec,add_zero,zero_add]
 change (_,add k (smul k ((j:Int)+1) (smul k (-1) (pw k (j+1) b))) (smul k ((j:Int)+1) (pw k (j+1) b)))=_
 rw [←scale_add,neg_cancel,smul_zero_vec];rfl

theorem KF_KG (k j:Nat)(z:V (k+1)) :
 KF k j (KG k j z)=smul (k+1) ((j:Int)+1) z ∧
 KG k j (KF k j z)=smul (k+1) ((j:Int)+1) z := by
 rcases z with ⟨a,b⟩
 constructor
 · simp only [KF,KG,smul,up_smul]
   rw [←scale_add,add_assoc,neg_cancel,add_zero]
 · simp only [KF,KG,smul,sub_cancel]

#print axioms KF_KG
end AltDefect.Integral
