import AltIntegralLiteral
namespace AltDefect.Integral
open AltDefect.Matrix
open AltDefect.CharTwo (hweight)

/-- Incidence up operator on all subsets; xtags split on their lowest-numbered variable. -/
def up : (k:Nat)→V k→V k
 | 0,_=>0
 | k+1,p=>(up k p.1,add k p.1 (up k p.2))
def Good : (k:Nat)→V k→Prop
 | 0,z=>z=0
 | k+1,z=>Good k z.1 ∧ constant k z.2=1

def fwd : (k:Nat)→V k→V k→V k
 | 0,_,x=>x
 | k+1,z,x=>(fwd k z.1 x.1,mul k z.2 (fwd k z.1 x.2))
def bwd : (k:Nat)→V k→V k→V k
 | 0,_,x=>x
 | k+1,z,x=>(bwd k z.1 x.1,bwd k z.1 (mul k (inv k z.2) x.2))

theorem fwd_add (k)(z x y:V k) : fwd k z (add k x y)=add k (fwd k z x) (fwd k z y) := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [add,fwd,ih,mul_add]
theorem fwd_smul (k)(z x:V k)(c:Int) : fwd k z (smul k c x)=smul k c (fwd k z x) := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [smul,fwd,ih,scale_mul]
theorem fwd_inv (k)(z:V k)(hz:Good k z)(x:V k) :
 bwd k z (fwd k z x)=x ∧ fwd k z (bwd k z x)=x := by
 induction k with
 | zero=>exact ⟨rfl,rfl⟩
 | succ k ih=>
   have h₁:=unit_inv k z.2 hz.2
   have h₂:mul k (inv k z.2) z.2=one k := by rw [mul_comm,h₁]
   cases x with
   | mk x y=>
     constructor
     · simp only [bwd,fwd,←mul_assoc,h₂,one_mul,(ih _ hz.1 _).1]
     · simp only [bwd,fwd,←mul_assoc,h₁,one_mul,(ih _ hz.1 _).2]
theorem conjugate_up (k)(z:V k)(hz:Good k z)(x:V k) :
 mul k z (fwd k z x)=fwd k z (up k x) := by
 induction k with
 | zero=>change z=0 at hz;rw [hz];exact Int.zero_mul _
 | succ k ih=>
   have flip (q:V k) : mul k z.1 (mul k z.2 q)=mul k z.2 (mul k z.1 q) := by
     rw [←mul_assoc,mul_comm k z.1 z.2,mul_assoc]
   simp only [mul,fwd,up,ih _ hz.1,flip,fwd_add,mul_add]

theorem good_tab (k)(h:Nat→Int)(h0:h 0=0)(h1:∀j,j<k→h (2^j)=1) : Good k (tab k h) := by
 induction k generalizing h with
 | zero=>exact h0
 | succ k ih=>
   constructor
   · apply ih
     · simpa using h0
     · intro i hi;have e:=h1 (i+1) (by omega)
       simpa [Nat.pow_succ,Nat.mul_comm] using e
   · change constant k (tab k (fun j=>h (2*j+1)))=1
     rw [const_tab];simpa using h1 0 (by omega)
theorem mod_pow_notzero (j:Nat) : 2^j%3≠0 := by
 induction j with
 | zero=>decide
 | succ j ih=>
   rw [Nat.pow_succ,Nat.mul_mod];have h:=Nat.mod_lt (2^j) (by decide:0<3)
   omega
theorem good_odd (d:Nat):Good (2*d+1) (tbit (2*d+1) (hweight (2*d+1))) := by
 apply good_tab
 · have m:(2^(2*d+1))%3=2 := by rw [Nat.pow_succ,Nat.mul_mod,mod_even]
   simp [bit,hweight,m]
 · intro i hi
   have h:=mod_pow_notzero i
   have m:(2^(2*d+1))%3=2 := by rw [Nat.pow_succ,Nat.mul_mod,mod_even]
   have hle:2^i≤2^(2*d+1) := Nat.pow_le_pow_right (by decide) (by omega)
   simp [bit,hweight,show (2^(2*d+1)-2^i)%3≠2 by omega]

theorem odd_integral_up_similarity (d:Nat) :
 let k:=2*d+1
 let H:=tbit k (hweight k)
 (∀x,reflected k (fwd k H x)=fwd k H (up k x)) ∧
 (∀x,bwd k H (fwd k H x)=x ∧ fwd k H (bwd k H x)=x) ∧
 (∀x y,fwd k H (add k x y)=add k (fwd k H x) (fwd k H y)) ∧
 (∀x c,fwd k H (smul k c x)=smul k c (fwd k H x)) := by
 refine ⟨?_,fwd_inv _ _ (good_odd d),fwd_add _ _,fwd_smul _ _⟩
 intro x;rw [reflected_mul];exact conjugate_up _ _ (good_odd d) _

#print axioms odd_integral_up_similarity
end AltDefect.Integral
