import AltColumns
namespace AltDefect.Matrix
open UlamGrowth UlamStructure AltDefect.Columns
/-- Fixed original middle letter 0 (before flipping), since s=a. -/
def entry (a b:Nat) : Bool := ulam (word a (a+b+1) a)
def rev (k i:Nat) : Nat := 2^k-(i+1)
theorem rev_lt (k i:Nat) : rev k i<2^k := by unfold rev;have:=Nat.two_pow_pos k;omega
theorem rev_rev (k i:Nat)(hi:i<2^k) : rev k (rev k i)=i := by unfold rev;omega

/-- After reversing the row coordinate, the no-carry factor means b is a submask of i. -/
theorem mask_sub (k i b:Nat)(hi:i<2^k)(hb:b<2^k) :
    noCarry (rev k i) b=true ↔ ∀ t, b.testBit t=true → i.testBit t=true := by
  simp only [noCarry,beq_iff_eq]
  constructor
  · intro e t ht
    have lo : t<k := by
      have h₁:=Nat.testBit_implies_ge ht
      apply Classical.byContradiction;intro h
      have h₂ : 2^k ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have := congrArg (fun n:Nat=>n.testBit t) e
    simp only [rev,Nat.testBit_and,Nat.zero_testBit,Nat.testBit_two_pow_sub_succ hi,
      decide_eq_true lo, Bool.true_and,ht,Bool.and_true] at this
    cases h:i.testBit t <;> simp_all
  · intro h
    apply Nat.eq_of_testBit_eq;intro t
    simp only [rev,Nat.testBit_and,Nat.zero_testBit,Nat.testBit_two_pow_sub_succ hi]
    cases ht:b.testBit t <;> simp [*]

theorem rev_entry (k i b:Nat)(hi:i<2^k)(hb:b<2^k) :
    entry (rev k i) b=true ↔
     (rev k i+b+1)%3≠2 ∧ ∀ t, b.testBit t=true→i.testBit t=true := by
  simp only [entry,word_test,test,Bool.and_eq_true,decide_eq_true_eq,mask_sub k i b hi hb]

theorem upper_impossible (k i b:Nat)(hi:i<2^k)(hb:b<2^k)(hg:i<b) :
   entry (rev k i) b=false := by
  cases h:entry (rev k i) b
  · rfl
  · have e := (rev_entry k i b hi hb).mp h
    have le:=Nat.le_of_testBit e.2
    omega

theorem mod_even (d:Nat) : (2^(2*d))%3=1 := by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [show 2*(d+1)=2*d+2 by omega,Nat.pow_add,Nat.mul_mod,ih]

theorem diagonal_even (d i:Nat)(hi:i<2^(2*d)) : entry (rev (2*d) i) i=true := by
  apply (rev_entry _ _ _ hi hi).mpr
  constructor
  · rw [show rev (2*d) i+i+1=2^(2*d) by unfold rev;omega,mod_even]
    decide
  · intro t;exact id

theorem odd_zero_row (d b:Nat)(hb:b<2^(2*d+1)) :
    entry (rev (2*d+1) 0) b=false := by
  have hz:=Nat.two_pow_pos (2*d+1)
  cases b with
  | succ b => exact upper_impossible _ _ _ hz hb (by omega)
  | zero =>
    have he : (2^(2*d+1))%3=2 := by rw [Nat.pow_succ,Nat.mul_mod,mod_even]
    cases h:entry (rev (2*d+1) 0) 0
    · rfl
    · obtain ⟨hf,_⟩:=(rev_entry _ _ _ hz hb).mp h
      rw [show rev (2*d+1) 0 + 0 + 1=2^(2*d+1) by unfold rev;omega,he] at hf
      contradiction

/-- The ordinary integer matrix action of the literal block, using a finite sum. -/
def sumI : Nat→(Nat→Int)→Int
  | 0,_=>0
  | n+1,f=>sumI n f+f n
def action (k:Nat)(f:Nat→Int)(a:Nat) : Int :=
  sumI (2^k) (fun b=>if entry a b then f b else 0)

theorem sum_cong {n:Nat}{f g:Nat→Int}(h:∀ i,i<n→f i=g i) : sumI n f=sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,sumI,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sum_stop (f:Nat→Int)(n i:Nat)(hi:i≤n)
    (h:∀ j,i≤j→j<n→f j=0): sumI n f=sumI i f := by
  induction n with
  | zero=>rw [show i=0 by omega]
  | succ n ih=>
    by_cases eq:i=n+1
    · rw [eq]
    · rw [sumI,h n (by omega) (by omega),Int.add_zero]
      exact ih (by omega) (fun j hj hj'=>h j hj (by omega))

theorem forward_eq (d i:Nat)(hi:i<2^(2*d))(f:Nat→Int) :
  action (2*d) f (rev (2*d) i)=
     sumI i (fun b=>if entry (rev (2*d) i) b then f b else 0)+f i := by
  unfold action
  rw [sum_stop _ _ (i+1) (by omega) (by
    intro j hj hj'
    rw [upper_impossible _ _ _ hi hj' (by omega)]
    rfl),sumI,diagonal_even d i hi]
  rfl


def approx (k:Nat)(z:Nat→Int) : Nat→(Nat→Int)
  | 0=>fun _=>0
  | n+1=>fun i=>if i=n then z (rev k n)-
          sumI n (fun t=>if entry (rev k n) t then approx k z n t else 0)
        else approx k z n i

theorem approx_stable (k:Nat)(z:Nat→Int)(n m i:Nat)(hm:m≤n)(hi:i<m) :
    approx k z n i=approx k z m i := by
  induction n with
  | zero=>rw [show m=0 by omega]
  | succ n ih=>
    by_cases he:m=n+1
    · rw [he]
    · simp only [approx,if_neg (by omega : i≠n),ih (by omega)]

def solve (k:Nat)(z:Nat→Int)(i:Nat) : Int := approx k z (i+1) i

theorem solve_row (d:Nat)(z:Nat→Int)(i:Nat)(hi:i<2^(2*d)) :
    action (2*d) (solve (2*d) z) (rev (2*d) i) = z (rev (2*d) i) := by
  rw [forward_eq d i hi]
  have eq : sumI i (fun b=>if entry (rev (2*d) i) b then solve (2*d) z b else 0)=
      sumI i (fun b=>if entry (rev (2*d) i) b then approx (2*d) z i b else 0) := by
    apply sum_cong
    intro j hj
    have hs : approx (2*d) z i j=solve (2*d) z j :=
      approx_stable _ _ _ _ _ (by omega) (by omega)
    rw [hs]
  rw [eq]
  simp only [solve,approx,if_pos rfl,if_true]
  omega

theorem even_integral_bijective (d:Nat)(z:Nat→Int) :
    ∃ f:Nat→Int, (∀ r,r<2^(2*d)→action (2*d) f r=z r) ∧
     (∀ g:Nat→Int,(∀ r,r<2^(2*d)→action (2*d) g r=z r)→
                     ∀ b,b<2^(2*d)→g b=f b) := by
  let f:=solve (2*d) z
  have hf (r:Nat)(hr:r<2^(2*d)):action (2*d) f r=z r := by
    have he:=solve_row d z (rev (2*d) r) (rev_lt _ _)
    simpa [rev_rev _ _ hr,f] using he
  refine ⟨f,hf,?_⟩
  intro g hg b
  induction b using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have eq := (hg (rev (2*d) i) (rev_lt _ _)).trans (hf _ (rev_lt _ _)).symm
    rw [forward_eq d i hi,forward_eq d i hi] at eq
    have e : sumI i (fun j=>if entry (rev (2*d) i) j then g j else 0)=
        sumI i (fun j=>if entry (rev (2*d) i) j then f j else 0) := by
      apply sum_cong;intro j hj;rw [ih j hj (by omega)]
    rw [e] at eq;omega

theorem entry_symm (a b:Nat) : entry a b=entry b a := by
  simp only [entry,word_test]
  simp only [test,noCarry,Nat.add_comm a b,Nat.and_comm a b]

theorem odd_kernel_witness (d:Nat) : ∃ f:Nat→Int,
   (∃ j,j<2^(2*d+1) ∧ f j ≠ 0) ∧
   ∀ r,r<2^(2*d+1) → action (2*d+1) f r=0 := by
  let k:=2*d+1
  let C:=rev k 0
  let f:=fun j:Nat=>if j=C then (1:Int) else 0
  refine ⟨f,⟨C,rev_lt k 0,by simp [f]⟩,?_⟩
  intro r hr
  have hz : entry r C=false := by rw [entry_symm];exact odd_zero_row d r hr
  unfold action
  have e: sumI (2^k) (fun j=>if entry r j then f j else 0)=sumI 0 (fun j => if entry r j then f j else 0) := by
    apply sum_stop _ _ _ (Nat.zero_le _)
    intro j _ _
    by_cases h:j=C
    · simp [h,hz]
    · simp [f,h]
  exact e

#print axioms rev_entry
#print axioms even_integral_bijective
#print axioms odd_kernel_witness
end AltDefect.Matrix
