import AltIntegralKernelStep
namespace AltDefect.Integral
namespace Ballot
/-- Pascal binomial coefficients, zero outside [0,n]. -/
def choose : Nat→Nat→Nat
 | 0,0=>1
 | 0,_+1=>0
 | _+1,0=>1
 | k+1,j+1=>choose k j+choose k (j+1)
theorem choose_0 (k:Nat) : choose k 0=1 := by cases k <;> rfl
theorem choose_above (k j:Nat)(h:k<j) : choose k j=0 := by
 induction k generalizing j with
 | zero=>cases j <;> first | rfl | omega
 | succ k ih=>cases j with
   | zero=>omega
   | succ j=>simp [choose,ih j (by omega),ih (j+1) (by omega)]
theorem choose_top (k:Nat) : choose k k=1 := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp [choose,ih,choose_above k (k+1) (by omega)]
theorem symm_sum (k i j:Nat)(h:i+j=k) : choose k i=choose k j := by
 induction k generalizing i j with
 | zero=>have hi:i=0:=by omega
         have hj:j=0:=by omega
         rw [hi,hj]
 | succ k ih=>
   cases i with
   | zero=>rw [choose_0,show j=k+1 by omega,choose_top]
   | succ i=>cases j with
     | zero=>rw [choose_0,show i+1=k+1 by omega,choose_top]
     | succ j=>simp only [choose]
               rw [ih i (j+1) (by omega),ih (i+1) j (by omega),Nat.add_comm]

/-- Number of free integer parameters in the denominator-cleared kernel recursion. -/
def paths : Nat→Nat→Nat
 | _,0=>0
 | 0,_+1=>1
 | k+1,j+1=>paths k j+paths k (j+2)
def layer (k j:Nat) : Nat := if j≤k then choose k ((k-j)/2) else 0

theorem layer_step (k j:Nat) : layer (k+1) (j+1)=layer k j+layer k (j+2) := by
 by_cases h:j≤k
 · by_cases h₂:j+2≤k
   · simp only [layer,if_pos (show j+1≤k+1 by omega),if_pos h,if_pos h₂]
     have e:(k+1-(j+1))/2=(k-(j+2))/2+1 := by omega
     have f:(k-j)/2=(k-(j+2))/2+1 := by omega
     rw [e,f,choose,Nat.add_comm]
   · simp [layer,h,h₂,show j+1≤k+1 by omega,show (k+1-(j+1))/2=0 by omega,
            show (k-j)/2=0 by omega,choose_0]
 · simp [layer,h,show ¬j+2≤k by omega,show ¬j+1≤k+1 by omega]

theorem layer_edge (k:Nat) : layer (k+1) 0=layer k 0+layer k 1 := by
 cases k with
 | zero=>rfl
 | succ k=>
   simp only [layer,if_pos (Nat.zero_le _),if_pos (show 1≤k+1 by omega),Nat.sub_zero]
   by_cases h:(k+1)%2=0
   · have hw:(k+1+1)/2=(k+1-1)/2+1 := by omega
     have hq:(k+1)/2=(k+1-1)/2+1 := by omega
     rw [hw,hq,choose,Nat.add_comm]
   · have hw:(k+1+1)/2=(k+1)/2+1 := by omega
     have hq:(k+1-1)/2=(k+1)/2 := by omega
     rw [hw,hq,choose,symm_sum (k+1) ((k+1)/2+1) ((k+1)/2) (by omega)]

theorem paths_zero (k:Nat) : paths k 0=0 := by cases k <;> rfl
theorem paths_delta (k j:Nat) : paths k (j+1)=paths k j+layer k j := by
 induction k generalizing j with
 | zero=>cases j <;> simp [paths,layer,choose]
 | succ k ih=>cases j with
   | zero=>
     rw [paths_zero,Nat.zero_add,layer_edge]
     change paths k 0+paths k 2=_
     rw [ih 1,ih 0,paths_zero];omega
   | succ j=>
     rw [layer_step]
     change paths k (j+1)+paths k (j+3)=(paths k j+paths k (j+2))+(layer k j+layer k (j+2))
     rw [ih j,ih (j+2)];omega
theorem paths_one (k:Nat) : paths k 1=choose k (k/2) := by
 rw [paths_delta k 0,paths_zero];simp [layer]

#print axioms paths_one
end Ballot
end AltDefect.Integral
