import AltEnd
namespace AltDefect.Columns
open UlamGrowth UlamStructure
def bits (a:Nat) : Nat := if a=0 then 0 else a.log2+1
def ones : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,a => ones d (a/2) + a%2
def test (a b:Nat) : Bool := decide ((a+b+1)%3≠2) && noCarry a b

theorem word_test (s a b:Nat) : ulam (word s (a+b+1) a)=test a b := by
  rw [alternating_single_flip]
  by_cases h:(a+b+1)%3=2 <;> simp [test,h]

theorem lt_width (a:Nat) : a<2^(bits a) := by
  by_cases h:a=0
  · subst a; decide
  · simp only [bits,if_neg h]
    exact (Nat.log2_lt h).mp (by omega)

theorem trunc (a b d:Nat) (ha:a<2^d) :
     noCarry a (b%2^d)= noCarry a b := by
  unfold noCarry
  have h : a &&& b < 2^d := Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [←Nat.mod_eq_of_lt ha, ←Nat.and_mod_two_pow, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt ha]

theorem mask_mul_add (a d q i:Nat) (ha:a<2^d) :
  noCarry a (2^d*q+i) = noCarry a i := by
  rw [←trunc a _ d ha,Nat.mul_add_mod_self_left, trunc a _ d ha]

theorem mask_add (a d b:Nat) (ha:a<2^d) :
   noCarry a (b+2^d)=noCarry a b := by
  simpa [Nat.add_comm] using mask_mul_add a d 1 b ha

theorem bits_mod3 (d:Nat) : (2^d)%3≠0 := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ];omega

def tally : Nat→(Nat→Nat)→Nat
  | 0,_=>0
  | n+1,f=>tally n f+f n

theorem tally_range (n:Nat)(f:Nat→Bool) :
   (List.range n).countP f=tally n (fun i=>(f i).toNat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    simp [tally,List.countP_cons,Bool.toNat]


theorem tally_plus (n m:Nat)(f:Nat→Nat) :
   tally (n+m) f=tally n f+tally m (fun j=>f (n+j)) := by
  induction m with
  | zero => simp [tally]
  | succ m ih => simp [tally,ih,Nat.add_assoc]

theorem tally_addf (n:Nat)(f g:Nat→Nat) :
  tally n (fun j=>f j+g j)=tally n f+tally n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,ih];omega

theorem tally_pairs (n:Nat)(f:Nat→Nat) :
   tally (2*n) f=tally n (fun j=>f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ];simp only [tally,ih];omega

theorem ones_le (d a:Nat) : ones d a ≤ d := by
  induction d generalizing a with
  | zero => exact Nat.zero_le _
  | succ d ih => simp only [ones];have := ih (a/2);omega

theorem mask_count (a d:Nat) :
   tally (2^d) (fun j=>(noCarry a j).toNat)=2^(d-ones d a) := by
  induction d generalizing a with
  | zero => simp [tally,ones,noCarry]
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2,tally_pairs]
    let q:=a/2
    have he : a=2*q ∨ a=2*q+1 := by dsimp [q];omega
    rcases he with he|he
    · rw [he]
      simp only [digits00,digits01,tally_addf,ih,ones]
      have h₀ : (2*q)/2=q := by omega
      have h₁ : (2*q)%2=0 := by omega
      rw [h₀,h₁];simp only [Nat.add_zero]
      rw [show d+1-ones d q = d-ones d q+1 by have:=ones_le d q;omega,Nat.pow_succ]
      omega
    · rw [he]
      simp only [digits10,digits11,Bool.toNat_false,Nat.add_zero,ih,ones]
      rw [show (2*q+1)/2=q by omega,show (2*q+1)%2=1 by omega]
      simp

theorem block_count (a d:Nat) (ha:a<2^d) :
  (List.range (3*2^d)).countP (test a)=2*2^(d-ones d a) := by
  let K:=2^d
  let f:=fun j=>(test a j).toNat
  let m:=fun j=>(noCarry a j).toNat
  have pt (j:Nat) : (f j+f (K+j))+f ((K+K)+j) = m j+m j := by
    dsimp only [f,m,test]
    have h₁:noCarry a (K+j)=noCarry a j := by simpa [Nat.add_comm] using mask_add a d j ha
    have h₂:noCarry a ((K+K)+j)=noCarry a j := by rw [Nat.add_assoc];rw [show noCarry a (K+(K+j))=noCarry a (K+j) by simpa [Nat.add_comm] using mask_add a d (K+j) ha,h₁]
    rw [h₁,h₂]
    have hk: K%3≠0 := bits_mod3 d
    cases noCarry a j
    · simp
    · simp only [Bool.and_true,Bool.toNat_true]
      let x:=a+j+1
      rw [show a+(K+j)+1=x+K by dsimp [x];omega,show a+(K+K+j)+1=x+K+K by dsimp [x];omega]
      change (decide (x%3≠2)).toNat+(decide ((x+K)%3≠2)).toNat+
        (decide ((x+K+K)%3≠2)).toNat=1+1
      rw [Nat.add_mod (x+K) K,Nat.add_mod x K]
      rcases (show K%3=1 ∨ K%3=2 by omega) with h|h <;>
        rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with u|u|u <;> rw [h,u] <;> decide
  rw [tally_range]
  change tally (3*K) f = _
  rw [show 3*K=(K+K)+K by omega,tally_plus (K+K),tally_plus K,
      ←tally_addf, ←tally_addf, (show (fun j => (f j + f (K+j)) + f ((K+K)+j)) =
       (fun j => m j+m j) by funext j;exact pt j),tally_addf]
  change tally (2^d) (fun j=>(noCarry a j).toNat)+_ = _
  rw [mask_count]
  omega

theorem hit_half (d p:Nat) (hp:¬2^(d+1)∣p) :
   ∃ q h, p*q=2^(d+1)*h+2^d := by
  by_cases he:p%2=1
  · refine ⟨2^d,p/2,?_⟩
    have hu : p=2*(p/2)+1 := by omega
    calc
      p*2^d=(2*(p/2)+1)*2^d := congrArg (·*2^d) hu
      _=2^(d+1)*(p/2)+2^d := by simp [Nat.pow_succ,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  · have hp₂ : p=2*(p/2) := by omega
    cases d with
    | zero => exfalso;apply hp;exact ⟨p/2,hp₂⟩
    | succ d =>
      have hh : ¬2^(d+1)∣p/2 := by
        intro ⟨h,eq⟩
        apply hp; refine ⟨h,?_⟩
        calc
          p=2*(p/2) := hp₂
          _=2^(d+1+1)*h := by rw [eq,Nat.pow_succ (2:Nat) (d+1)];simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      obtain ⟨q,h,eq⟩:=hit_half d (p/2) hh
      refine ⟨q,h,?_⟩
      calc
        p*q=2*(p/2*q) := (congrArg (·*q) hp₂).trans (Nat.mul_assoc _ _ _)
        _=2^(d+1+1)*h+2^(d+1) := by rw [eq];simp [Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
termination_by d

def Period (a p:Nat) : Prop := ∀ b, test a (b+p)=test a b

theorem period_mul {a p:Nat} (hp:Period a p) (q:Nat) : Period a (p*q) := by
  intro b
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,←Nat.add_assoc,hp,ih]

theorem period_full (a:Nat) : Period a (3*2^(bits a)) := by
  intro b
  have ha:=lt_width a
  have hM : noCarry a (b+3*2^(bits a))=noCarry a b := by
    simpa [Nat.add_comm,Nat.mul_comm] using mask_mul_add a (bits a) 3 b ha
  simp only [test,hM]
  congr 1
  rw [show (a+(b+3*2^(bits a))+1)%3=(a+b+1)%3 by omega]

theorem mask_top (a:Nat) (ha:0<a) :
   noCarry a (2^a.log2)=false := by
  have top : a.testBit a.log2=true := by
    have hlow:=Nat.log2_self_le (n:=a) (by omega)
    obtain ⟨i,hi,ht⟩:=Nat.ge_two_pow_implies_high_bit_true hlow
    have he : i≤a.log2 := (Nat.le_log2 (n:=a) (by omega)).mpr (Nat.testBit_implies_ge ht)
    have e:i=a.log2 := by omega
    simpa [e] using ht
  have hne : a &&& (2^a.log2) ≠ 0 := by
    intro h
    have e:=congrArg (fun n:Nat=>n.testBit a.log2) h
    simp [top,Nat.testBit_two_pow_self] at e
  simp [noCarry,hne]

theorem mask_zero (a:Nat) : noCarry a 0=true := by simp [noCarry]

theorem mask_period_divides (a p:Nat)(hp:Period a p) : 2^(bits a)∣p := by
  by_cases az : a=0
  · simp [az,bits]
  · apply Classical.byContradiction;intro hn
    let d:=a.log2
    let K:=2^(d+1)
    have hd:bits a=d+1 := by simp [bits,az,d]
    have ha:a<K := by simpa [K,←hd] using lt_width a
    have hm : K%3≠0 := bits_mod3 (d+1)
    obtain ⟨q,t,eq⟩:=hit_half d p (by simpa [hd] using hn)
    have get (b:Nat) (hb:noCarry a b=true) (hv:(a+b+1)%3≠2)
        (hshift:noCarry a (b+p*q)=false) : False := by
      have hh:=period_mul hp q b
      simp [test,hb,hv,hshift] at hh
    have a0 := mask_zero a
    have aK : noCarry a K=true := by simpa [K] using (mask_add a (d+1) 0 ha).trans a0
    have bad₀ : noCarry a (p*q)=false := by
      rw [eq,mask_mul_add a (d+1) t _ ha];exact mask_top a (by omega)
    by_cases hv:(a+1)%3=2
    · have hv' : (a+K+1)%3≠2 := by
        rw [show a+K+1=(a+1)+K by omega,Nat.add_mod,hv]
        rcases (show K%3=1 ∨ K%3=2 by omega) with h|h <;> rw [h] <;> decide
      apply get K aK hv'
      have e : noCarry a (K+p*q)=noCarry a (p*q) := by simpa only [K,Nat.add_comm (p*q) (2^(d+1))] using mask_add a (d+1) (p*q) ha
      exact e.trans bad₀
    · exact get 0 a0 (by simpa using hv) (by simpa using bad₀)

theorem hit_three (x K:Nat)(hk:K%3≠0) : ∃ t, (x+K*t)%3=2 := by
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;>
    rcases (show K%3=1 ∨ K%3=2 by omega) with k|k
  · exact ⟨2,by rw [Nat.add_mod,Nat.mul_mod,h,k] <;> decide⟩
  · exact ⟨1,by rw [Nat.mul_one,Nat.add_mod,h,k] <;> decide⟩
  · exact ⟨1,by rw [Nat.mul_one,Nat.add_mod,h,k] <;> decide⟩
  · exact ⟨2,by rw [Nat.add_mod,Nat.mul_mod,h,k] <;> decide⟩
  · exact ⟨0,by simpa using h⟩
  · exact ⟨0,by simpa using h⟩

theorem three_period_divides (a p:Nat)(hp:Period a p) : 3∣p := by
  apply Classical.byContradiction;intro hn
  have hn' : p%3≠0 := by intro h;exact hn (Nat.dvd_of_mod_eq_zero h)
  let d:=bits a
  let K:=2^d
  obtain ⟨t,e⟩:=hit_three (a+p+1) K (bits_mod3 d)
  have he : (a+K*t+p+1)%3=2 := by rw [show a+K*t+p+1=a+p+1+K*t by omega];exact e
  have ha : (a+K*t+1)%3≠2 := by
    intro bad
    rw [show a+K*t+p+1=(a+K*t+1)+p by omega,Nat.add_mod,bad] at he
    rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> omega
  have hmask:noCarry a (K*t)=true := by
    simpa [K] using (mask_mul_add a d t 0 (lt_width a)).trans (mask_zero a)
  have pr:=hp (K*t)
  simp only [test,Nat.add_assoc] at pr he ha
  simp [he,ha,hmask,Nat.add_assoc] at pr

theorem period_iff (a p:Nat) : Period a p ↔ (3*2^(bits a))∣p := by
  constructor
  · intro h
    obtain ⟨q,hq⟩:=mask_period_divides a p h
    have e : p%3=0 := Nat.mod_eq_zero_of_dvd (three_period_divides a p h)
    rw [hq,Nat.mul_mod] at e
    have hK:=bits_mod3 (bits a)
    have eq : q%3=0 := by
      rcases (show (2^(bits a))%3=1 ∨ (2^(bits a))%3=2 by omega) with u|u <;>
        rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with v|v|v <;>
        rw [u,v] at e <;> first | exact v | contradiction
    obtain ⟨t,ht⟩:=Nat.dvd_of_mod_eq_zero eq
    exact ⟨t,by rw [hq,ht];simp [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]⟩
  · rintro ⟨q,rfl⟩;exact period_mul (period_full a) q

theorem eventual_period_iff (s a p:Nat) :
   (∃ N, ∀ b, N≤b → ulam (word s (a+(b+p)+1) a)=ulam (word s (a+b+1) a)) ↔
        (3*2^(bits a))∣p := by
  simp only [word_test]
  constructor
  · rintro ⟨N,h⟩
    apply (period_iff a p).mp
    intro b
    let T:=3*2^(bits a)
    have ht: 0<T := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hl : N≤T*N := Nat.le_mul_of_pos_left _ ht
    have per:=period_mul (period_full a) N
    have eq:=h (b+T*N) (by omega)
    rw [show b+T*N+p=b+p+T*N by omega,per,per] at eq
    exact eq
  · intro h;exact ⟨0,fun b _=>(period_iff a p).mpr h b⟩

theorem literal_period_count (s a:Nat) :
  (List.range (3*2^(bits a))).countP (fun b=>ulam (word s (a+b+1) a))=
    2*2^(bits a-ones (bits a) a) := by
  simp only [word_test];exact block_count a _ (lt_width a)

#print axioms eventual_period_iff
#print axioms literal_period_count
end AltDefect.Columns
