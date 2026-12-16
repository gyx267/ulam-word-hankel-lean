
import ModularWordArithmetic

namespace LoopOccupancy
open ModularRecursion ModularWordArithmetic

def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => copies w n ++ w

theorem copies_length (w : List Bool) (n : Nat) : (copies w n).length = n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ k ih => simp [copies,ih,Nat.succ_mul]

theorem copies_valid (u s x : List Bool) (n : Nat)
    (hu : 20≤u.length) (hs : 20≤s.length) (hS : Safe u)
    (hM : memoryState u = memoryState s) (hQ : Safe (s++x))
    (hloop : memoryState (s++x) = memoryState s) :
    Safe (u++copies x n) ∧ memoryState (u++copies x n) = memoryState s := by
  induction n with
  | zero => simpa [copies] using And.intro hS hM
  | succ n ih =>
    have hL : 20≤(u++copies x n).length := by simp; omega
    have h := transfer_append (u++copies x n) s x hL hs ih.1 ih.2 hQ
    exact ⟨by simpa [copies,List.append_assoc] using h.1,
      by simpa [copies,List.append_assoc] using h.2.trans hloop⟩

theorem append_zero_mod3 (u v : List Bool) (t : Nat) (hl : v.length = 2*t)
    (hv : bin v % 3 = 0) : bin (u++v) % 3 = bin u % 3 := by
  rw [bin_append,Nat.add_mod,Nat.mul_mod,hl,pow_even_mod3,hv]
  simp

theorem copies_zero_mod3 (u : List Bool) (n : Nat) (t : Nat) (hl : u.length=2*t)
    (hu : bin u % 3=0) : bin (copies u n) % 3 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,append_zero_mod3 _ u t hl hu,ih]

theorem append_mod16 (u v : List Bool) (hv : 4≤v.length) : bin (u++v) %16 = bin v %16 := by
  have hpow : (2^v.length) % 16 = 0 := by
    rw [show v.length=4+(v.length-4) by omega, Nat.pow_add,Nat.mul_mod]
    simp
  rw [bin_append,Nat.add_mod,Nat.mul_mod,hpow]
  simp

theorem same_end_mod16 (u s e : List Bool) (hu : 20≤u.length) (hs : 20≤s.length)
    (h : ending19 u = ending19 s) : bin (u++e) % 16 = bin (s++e) % 16 := by
  have hU : List.take (u.length-19) u ++ ending19 u = u := List.take_append_drop _ _
  have hS : List.take (s.length-19) s ++ ending19 s = s := List.take_append_drop _ _
  have hU' : 4 ≤ (ending19 u++e).length := by simp [ending19]; omega
  have hS' : 4 ≤ (ending19 s++e).length := by simp [ending19]; omega
  calc
    bin (u++e) % 16 = bin (List.take (u.length-19) u ++ (ending19 u++e)) % 16 := by rw [← List.append_assoc, hU]
    _ = bin (ending19 u++e) % 16 := append_mod16 _ _ hU'
    _ = bin (ending19 s++e) % 16 := by rw [h]
    _ = bin (List.take (s.length-19) s ++ (ending19 s++e)) % 16 := (append_mod16 _ _ hS').symm
    _ = bin (s++e) % 16 := by rw [← List.append_assoc, hS]

theorem coin3_8 (k : Nat) (hk : 14≤k) : ∃ a b : Nat, 3*a+8*b=k := by
  by_cases h0 : k%3=0
  · exact ⟨k/3,0,by have h := Nat.mod_add_div k 3; omega⟩
  by_cases h1 : k%3=1
  · exact ⟨(k-16)/3,2,by have h := Nat.mod_add_div (k-16) 3; omega⟩
  · exact ⟨(k-8)/3,1,by have h := Nat.mod_add_div (k-8) 3; omega⟩

theorem represent_padding (n : Nat) (hn : 56≤n) (hd : n%4=0) :
    ∃ a b : Nat, 12*a+32*b=n := by
  have hk : 14≤n/4 := by omega
  obtain ⟨a,b,h⟩ := coin3_8 (n/4) hk
  exact ⟨a,b,by omega⟩

#print axioms copies_valid
#print axioms same_end_mod16
#print axioms represent_padding

theorem append_mod3 (u v : List Bool) :
    bin (u++v) % 3 = ((bin u % 3)*(2^v.length % 3)+bin v % 3)%3 := by
  rw [bin_append,Nat.add_mod,Nat.mul_mod,Nat.mod_add_mod]

theorem pow_mod3_values (n : Nat) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  have h := Nat.mod_add_div n 2
  by_cases he : n%2=0
  · left
    rw [show n=2*(n/2) by omega,pow_even_mod3]
  · right
    rw [show n=2*(n/2)+1 by omega,pow_odd_mod3]

theorem choose_product (a v r : Nat) (ha : a=1 ∨ a=2) (hv : v<3) (hr : r<3) :
    ∃ b : Nat, b<3 ∧ (b*a+v)%3=r := by
  have hV : v=0 ∨ v=1 ∨ v=2 := by omega
  have hR : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases ha with rfl|rfl <;> rcases hV with rfl|rfl|rfl <;>
    rcases hR with rfl|rfl|rfl <;>
    first
    | exact ⟨0,by decide,by decide⟩
    | exact ⟨1,by decide,by decide⟩
    | exact ⟨2,by decide,by decide⟩

theorem choose_comp3 (p r : Nat) (hp : p=1 ∨ p=2) (hr : r<3) :
    ∃ b : Nat, b<3 ∧ (r+b+1)%3=p := by
  have hR : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hp with rfl|rfl <;> rcases hR with rfl|rfl|rfl <;>
    first
    | exact ⟨0,by decide,by decide⟩
    | exact ⟨1,by decide,by decide⟩
    | exact ⟨2,by decide,by decide⟩

theorem complement_mod (w : List Bool) (m : Nat) :
    (bin (flip w)%m + bin w%m + 1)%m = (2^w.length)%m := by
  rw [Nat.add_assoc,Nat.mod_add_mod,← Nat.add_assoc,Nat.add_comm (bin (flip w)) (bin w % m),
    Nat.add_assoc,Nat.mod_add_mod,← Nat.add_assoc,Nat.add_comm (bin w) (bin (flip w)),
    complement_value]

theorem flipped_mod16 (w : List Bool) (hw : 4≤w.length) (r : Nat)
    (hr : r<16) (h : bin w%16=15-r) : bin (flip w)%16=r := by
  have hc := complement_mod w 16
  have hp : (2^w.length) % 16 = 0 := by
    rw [show w.length=4+(w.length-4) by omega,Nat.pow_add,Nat.mul_mod]
    simp
  rw [hp,h] at hc
  have hu := Nat.mod_lt (bin (flip w)) (by decide : 0<16)
  omega

theorem flipped_mod3 (w : List Bool) (r b : Nat) (hr : r<3)
    (h : bin w%3=b) (hB : (r+b+1)%3=2^w.length%3) : bin (flip w)%3=r := by
  have hc := complement_mod w 3
  rw [h,← hB] at hc
  have hu := Nat.mod_lt (bin (flip w)) (by decide : 0<3)
  omega

theorem crt48 (x r : Nat) (hr : r<48) (h2 : x%16=r%16) (h3 : x%3=r%3) : x%48=r := by
  have h16 := Nat.mod_mod_of_dvd x (by decide : 16∣48)
  have h33 := Nat.mod_mod_of_dvd x (by decide : 3∣48)
  have hlt := Nat.mod_lt x (by decide : 0<48)
  omega

#print axioms copies_zero_mod3
#print axioms append_mod3
#print axioms choose_product
#print axioms choose_comp3
#print axioms flipped_mod16
#print axioms flipped_mod3
#print axioms crt48

end LoopOccupancy

