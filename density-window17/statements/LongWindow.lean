import Window
namespace UlamWindowLong
open UlamGrowth UlamWindowLean

def seg (f : Nat→Nat) (m : Nat) : Nat→Nat
 | 0 => 0
 | l+1 => seg f m l+f (m+l)

theorem seg_add (f : Nat→Nat) (m a b : Nat) : seg f m (a+b)=seg f m a+seg f (m+a) b := by
 induction b with
 | zero => simp [seg]
 | succ b ih => simp [seg,Nat.add_succ, ih,Nat.add_assoc]

def liftAt (h n : Nat) := 2^(h-n)*count n

theorem scaled (h m b : Nat) (hm:m+b≤h) :
   seg (liftAt h) m (b+1) = 2^(h-(m+b))*layers b m := by
 induction b with
 | zero => simp [seg, liftAt, layers]
 | succ b ih =>
   rw [seg,ih (by omega)]
   change 2^(h-(m+b))*layers b m+2^(h-(m+(b+1)))*count (m+(b+1)) =
     2^(h-(m+(b+1)))*(count (m+(b+1))+2*layers b m)
   have e : h-(m+b) = (h-(m+(b+1)))+1 := by omega
   rw [e,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.add_comm]

theorem count_upper (n : Nat) : count n≤2^n := by
  have t:=mass_mono n (f:=fun x=>(ulam x).toNat) (g:=fun _=>1)
    (by intro x _; change (ulam x).toNat≤1; cases ulam x <;> decide)
  simpa [mass_const,count] using t

theorem one_upper (h n : Nat) (hn:n≤h) : liftAt h n≤2^h := by
  calc
   _ ≤ 2^(h-n)*2^n := Nat.mul_le_mul_left _ (count_upper n)
   _ = _ := by rw [← Nat.pow_add,show h-n+n=h by omega]

theorem seg_upper (h m l : Nat) (hl:m+l≤h+1) : seg (liftAt h) m l ≤ l*2^h := by
 induction l with
 | zero => simp [seg]
 | succ l ih =>
   rw [seg,Nat.succ_mul]
   exact Nat.add_le_add (ih (by omega)) (one_upper h (m+l) (by omega))

theorem block_upper {t : Nat} (hw:∀m,16<m → layers 16 m≤2^m*t)
    (h m : Nat) (hm:16<m) (hh:m+16≤h) :
    seg (liftAt h) m 17 ≤ t*2^(h-16) := by
  rw [scaled _ _ _ hh]
  calc
    _ ≤ 2^(h-(m+16))*(2^m*t) := Nat.mul_le_mul_left _ (hw m hm)
    _ = _ := by rw [←Nat.mul_assoc,←Nat.pow_add,show h-(m+16)+m=h-16 by omega,Nat.mul_comm]

theorem full_blocks {t : Nat} (hw:∀m,16<m → layers 16 m≤2^m*t)
    (h m k : Nat) (hm:16<m) (hh:m+17*k≤h+1) :
    seg (liftAt h) m (17*k) ≤ k*(t*2^(h-16)) := by
 induction k with
 | zero => simp [seg]
 | succ k ih =>
   rw [Nat.mul_succ] at hh
   rw [Nat.mul_succ 17 k,seg_add,Nat.succ_mul k (t*2^(h-16))]
   have b₁:m+17*k≤h+1:=by omega
   have b₂:16<m+17*k:=by omega
   have b₃:m+17*k+16≤h:=by omega
   exact Nat.add_le_add (ih b₁) (block_upper hw h (m+17*k) b₂ b₃)

theorem with_remainder {t : Nat} (hw:∀m,16<m → layers 16 m≤2^m*t)
    (h m k r : Nat) (hm:16<m) (hh:m+(17*k+r)≤h+1) :
    seg (liftAt h) m (17*k+r) ≤ k*(t*2^(h-16))+r*2^h := by
  rw [seg_add]
  exact Nat.add_le_add (full_blocks hw h m k hm (by omega)) (seg_upper h (m+17*k) r (by omega))

theorem any_start {t : Nat} (hw:∀m,16<m → layers 16 m≤2^m*t)
    (h m k r : Nat) (hh:m+(17+(17*k+r))≤h+1) :
    seg (liftAt h) m (17+(17*k+r)) ≤ 17*2^h + (k*(t*2^(h-16))+r*2^h) := by
  rw [seg_add]
  exact Nat.add_le_add (seg_upper h m 17 (by omega))
      (with_remainder hw h (m+17) k r (by omega) (by omega))

end UlamWindowLong
