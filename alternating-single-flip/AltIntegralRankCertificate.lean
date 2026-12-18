import AltIntegralRationalRank
namespace AltDefect.Integral
namespace RationalRank
open AltDefect.Matrix
open AltDefect.CharTwo (hweight)

def flatten : (s:Shape)→Free s→List Int
 | .none,_=>[]
 | .line,x=>[x]
 | .pair a b,t=>flatten a t.1 ++ flatten b t.2
def expand : (s:Shape)→List Int→Free s
 | .none,_=>()
 | .line,x=>x.headD 0
 | .pair a b,t=>(expand a (t.take (width a)),expand b (t.drop (width a)))
theorem flatten_len (s)(t:Free s) : (flatten s t).length=width s := by
 induction s with
 | none=>rfl
 | line=>rfl
 | pair a b ih ih'=>simp [flatten,width,ih,ih']
theorem expand_flatten (s)(t:Free s) : expand s (flatten s t)=t := by
 induction s with
 | none=>rfl
 | line=>rfl
 | pair a b ih ih'=>cases t;simp only [expand,flatten,List.take_left' (flatten_len _ _),
                       List.drop_left' (flatten_len _ _),ih,ih']
theorem flatten_expand (s)(l:List Int)(h:l.length=width s) : flatten s (expand s l)=l := by
 induction s generalizing l with
 | none=>cases l <;> simp_all [width,flatten]
 | line=>cases l with
   | nil=>simp [width] at h
   | cons a l=>cases l <;> simp_all [width,flatten,expand]
 | pair a b ih ih'=>
   have ha:width a≤l.length := by rw [h];simp [width]
   have hb:(l.drop (width a)).length=width b := by rw [List.length_drop,h];change width a+width b-width a=width b;omega
   simp only [flatten,expand,ih _ (List.length_take_of_le ha),ih' _ hb,List.take_append_drop]

theorem bwd_add (k)(z x y:V k) : bwd k z (add k x y)=add k (bwd k z x) (bwd k z y) := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [add,bwd,ih,mul_add]
theorem bwd_smul (k)(z x:V k)(c:Int):bwd k z (smul k c x)=smul k c (bwd k z x) := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [smul,bwd,ih,←scale_mul]
theorem fwd_zero (k)(z:V k):fwd k z (zero k)=zero k := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [fwd,zero,ih,mul_zero]
theorem bwd_zero (k)(z:V k):bwd k z (zero k)=zero k := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only [bwd,zero,ih,mul_zero]

theorem tab_zero_test (k)(f:Nat→Int) : tab k f=zero k ↔ ∀i,i<2^k→f i=0 := by
 induction k generalizing f with
 | zero=>
   change f 0=0 ↔ _
   constructor
   · intro hh i hi;rw [show i=0 by simpa using hi];exact hh
   · intro hh;exact hh _ (by decide)
 | succ k ih=>
   change (tab k (fun j=>f (2*j)),tab k (fun j=>f (2*j+1)))=(zero k,zero k) ↔ _
   constructor
   · intro e i hi
     have h₀:= (ih (fun j=>f (2*j))).mp (congrArg Prod.fst e)
     have h₁:= (ih (fun j=>f (2*j+1))).mp (congrArg Prod.snd e)
     have q:i/2<2^k:=by rw [Nat.pow_succ] at hi;omega
     rcases (show i=2*(i/2)∨i=2*(i/2)+1 by omega) with h|h
     · exact h ▸ h₀ _ q
     · exact h ▸ h₁ _ q
   · intro hh
     apply Prod.ext
     · apply (ih _).mpr;intro i hi;apply hh;rw [Nat.pow_succ];omega
     · apply (ih _).mpr;intro i hi;apply hh;rw [Nat.pow_succ];omega
theorem literal_zero_iff (k)(x:V k) : reflected k x=zero k ↔ ∀a,a<2^k→action k (coeff k x) a=0 := by
 unfold reflected;rw [tab_zero_test]
 constructor
 · intro h a ha;have e:=h (rev k a) (rev_lt _ _);simpa [rev_rev _ _ ha] using e
 · intro h i _;exact h _ (rev_lt _ _)

def H (k:Nat):=tbit k (hweight k)
def toFree (d)(x:V (2*d+1)) := pack (2*d+1) 1 (bwd _ (H _) x)
def fromFree (d)(t:Free (shape (2*d+1) 1)) := fwd _ (H _) (unpack (2*d+1) 1 t)

theorem toFree_add (d)(x y:V (2*d+1)) :
 toFree d (add _ x y)=plus _ (toFree d x) (toFree d y) := by simp only [toFree,bwd_add,pack_add]
theorem toFree_smul (d)(x:V (2*d+1))(c:Int) :
 toFree d (smul _ c x)=scale _ c (toFree d x) := by simp only [toFree,bwd_smul,pack_scale]

theorem odd_literal_rational_kernel_certificate (d:Nat) :
 let k:=2*d+1
 let c:=(den k 1:Int)
 0<c ∧ width (shape k 1)=Ballot.choose k (k/2) ∧
 (∀t:Free (shape k 1),∀a,a<2^k→action k (coeff k (fromFree d t)) a=0) ∧
 (∀x:V k,(∀a,a<2^k→action k (coeff k x) a=0)→fromFree d (toFree d x)=smul k c x) ∧
 (∀t:Free (shape k 1),toFree d (fromFree d t)=scale _ c t) := by
 let k:=2*d+1
 have hg:Good k (H k):=good_odd d
 have sim (x:V k) : reflected k (fwd k (H k) x)=fwd k (H k) (up k x) := by
   rw [reflected_mul];exact conjugate_up _ _ hg _
 refine ⟨by exact_mod_cast den_pos k 1,(width_paths _ _).trans (Ballot.paths_one _),?_,?_,?_⟩
 · intro t;apply (literal_zero_iff _ _).mp
   rw [fromFree,sim];have v:=unpack_valid k 1 t
   change up k (unpack k 1 t)=zero k at v
   rw [v,fwd_zero]
 · intro x hx
   have a:=(literal_zero_iff _ _).mpr hx
   have e:=sim (bwd k (H k) x)
   rw [(fwd_inv _ _ hg _).2,a] at e
   have y:=congrArg (bwd k (H k)) e
   change bwd k (H k) (zero k)=bwd k (H k) (fwd k (H k) (up k (bwd k (H k) x))) at y
   rw [bwd_zero,(fwd_inv _ _ hg _).1] at y
   have hy:pw k 1 (bwd k (H k) x)=zero k := y.symm
   unfold fromFree toFree
   rw [unpack_pack k 1 _ hy,fwd_smul,(fwd_inv _ _ hg _).2]
 · intro t;unfold toFree fromFree
   rw [(fwd_inv _ _ hg _).1,pack_unpack]

#print axioms odd_literal_rational_kernel_certificate
end RationalRank
end AltDefect.Integral
