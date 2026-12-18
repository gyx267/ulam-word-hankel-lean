import AltCharTwoKernel
namespace AltDefect.CharTwo

/-- Explicit indexing; no assumption about finite-set library instances. -/
def bound (k:Nat) := 2^(2^k)
theorem bound_pos (k:Nat) : 0<bound k := Nat.two_pow_pos _
theorem bound_succ (k:Nat) : bound (k+1)=bound k*bound k := by
 unfold bound;rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
def enc : (k:Nat)→V k→Nat
 | 0,x=>x.toNat
 | k+1,x=>enc k x.1+bound k*enc k x.2
def dec : (k:Nat)→Nat→V k
 | 0,n=>decide (n≠0)
 | k+1,n=>(dec k (n%bound k),dec k (n/bound k))

theorem enc_lt (k)(x:V k) : enc k x<bound k := by
 induction k with
 | zero=>cases x <;> decide
 | succ k ih=>
   rw [bound_succ]
   have small:=ih x.1
   have h₂:enc k x.2+1≤bound k:=ih x.2
   calc enc (k+1) x < bound k + bound k*enc k x.2 := Nat.add_lt_add_right small _
        _ = bound k*(enc k x.2+1) := by rw [Nat.mul_succ,Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem dec_enc (k)(x:V k) : dec k (enc k x)=x := by
 induction k with
 | zero=>cases x <;> rfl
 | succ k ih=>cases x with
   | mk x y=>
     simp [enc,dec,Nat.add_mul_div_left _ _ (bound_pos k),Nat.mod_eq_of_lt (enc_lt k x),
       Nat.div_eq_of_lt (enc_lt k x),ih]

theorem enc_dec (k i:Nat)(hi:i<bound k) : enc k (dec k i)=i := by
 induction k generalizing i with
 | zero=>
   change i<2 at hi
   have e:i=0∨i=1:=by omega
   rcases e with h|h <;> subst i <;> rfl
 | succ k ih=>
   rw [bound_succ] at hi
   have q:= (Nat.div_lt_iff_lt_mul (bound_pos k)).mpr hi
   simp only [dec,enc,ih _ (Nat.mod_lt _ (bound_pos k)),ih _ q,Nat.mod_add_div]

def kernelMap (d)(y:V (2*d)) : V (2*d) := mul (2*d) (v d) (mul (2*d) (u d) y)
theorem kernelMap_add (d)(y z:V (2*d)) :
   kernelMap d (add (2*d) y z)=add (2*d) (kernelMap d y) (kernelMap d z) := by
   simp only [kernelMap,mul_add]

def WordKernel (d:Nat) := {p:V (2*d+1) // ∀r,r<2^(2*d+1) → boolMatrix (2*d+1) p r=false}
def encodeKernel (d)(p:WordKernel d) : Fin (bound (2*d)) := ⟨enc _ p.val.2,enc_lt _ _⟩
def decodeKernel (d)(i:Fin (bound (2*d))) : WordKernel d :=
 let y:=dec (2*d) i.val
 ⟨(kernelMap d y,y),(odd_literal_kernel_graph d _ _).mpr rfl⟩

theorem odd_kernel_exact_size (d:Nat) :
  (∀p:WordKernel d,decodeKernel d (encodeKernel d p)=p) ∧
  (∀i:Fin (2^(2^(2*d))),encodeKernel d (decodeKernel d i)=i) := by
  constructor
  · rintro ⟨⟨x,y⟩,hp⟩
    apply Subtype.eq
    change (kernelMap d (dec _ (enc _ y)),dec _ (enc _ y))=(x,y)
    rw [dec_enc]
    have h: x=kernelMap d y := (odd_literal_kernel_graph d x y).mp hp
    rw [h]
  · intro i;apply Fin.ext
    exact enc_dec _ _ i.isLt

#print axioms odd_kernel_exact_size
end AltDefect.CharTwo
