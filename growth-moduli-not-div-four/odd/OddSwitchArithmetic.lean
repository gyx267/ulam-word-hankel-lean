import OddSwitchConstants
namespace OddUlamCandidate

def ME (q a b : Nat) : Prop := a % q = b % q
theorem meAdd {q a b c d : Nat} (h : ME q a b) (g : ME q c d) :
    ME q (a+c) (b+d) := by
  unfold ME at *
  rw [Nat.add_mod a c q, Nat.add_mod b d q, h, g]
theorem meMul {q a b c d : Nat} (h : ME q a b) (g : ME q c d) :
    ME q (a*c) (b*d) := by
  unfold ME at *
  rw [Nat.mul_mod a c q, Nat.mul_mod b d q, h, g]
theorem meRfl (q a : Nat) : ME q a a := rfl
theorem meSymm {q a b : Nat} (h : ME q a b) : ME q b a := h.symm
theorem meTrans {q a b c : Nat} (h : ME q a b) (g : ME q b c) : ME q a c := h.trans g
theorem meMod (q a : Nat) : ME q (a % q) a := Nat.mod_mod _ _
theorem meMultiple (q k x : Nat) : ME q (x+q*k) x := Nat.add_mul_mod_self_left _ _ _
theorem mePow {q a b : Nat} (h : ME q a b) (n : Nat) : ME q (a^n) (b^n) := by
  induction n with
  | zero => exact meRfl _ _
  | succ n ih => simpa only [Nat.pow_succ] using meMul ih h

def i2 (q : Nat) := (q+1)/2
theorem inv2 {q : Nat} (h : q%2 = 1) : ME q (2*i2 q) 1 := by
  rw [show 2*i2 q=1+q*1 by unfold i2; omega]
  exact meMultiple _ _ _

def i3 (q : Nat) := if q%3=1 then (2*q+1)/3 else (q+1)/3
theorem inv3 {q : Nat} (h : q%3 ≠ 0) : ME q (3*i3 q) 1 := by
  unfold i3
  split <;> rename_i t
  · rw [show 3*((2*q+1)/3)=1+q*2 by omega]; exact meMultiple _ _ _
  · rw [show 3*((q+1)/3)=1+q*1 by omega]; exact meMultiple _ _ _

theorem scaleGap {q g : Nat} (hodd : q%2=1) (h : q%3=0 → g%3=0) :
    ∃ z, ME q (z*(3*2^29)) g := by
  have pp : ME q (i2 q ^ 29 * 2 ^ 29) 1 := by
    simpa only [Nat.mul_pow,Nat.one_pow,Nat.mul_comm] using mePow (inv2 hodd) 29
  by_cases h3 : q%3=0
  · refine ⟨(g/3)*i2 q^29,?_⟩
    have hv : g/3*3=g := by have := h h3; omega
    rw [show (g/3*i2 q^29)*(3*2^29) = (g/3*3)*(i2 q^29*2^29) by ac_rfl]
    simpa only [hv,Nat.mul_one] using meMul (meRfl q (g/3*3)) pp
  · refine ⟨g*i3 q*i2 q^29,?_⟩
    have hh : ME q (i3 q*3) 1 := by simpa only [Nat.mul_comm] using inv3 h3
    simpa only [Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      meMul (meMul (meRfl q g) hh) pp

theorem cancelAdd {q a b c : Nat} (hq : 0 < q) (h : ME q (a+c) (b+c)) :
    ME q a b := by
  have e := meAdd h (meRfl q (q-c%q))
  have h0 : ME q (c+(q-c%q)) 0 := by
    have hm := meAdd (meSymm (meMod q c)) (meRfl q (q-c%q))
    rw [show c%q+(q-c%q)=q by have := Nat.mod_lt c hq; omega] at hm
    exact meTrans hm (by unfold ME; simp)
  rw [Nat.add_assoc,Nat.add_assoc] at e
  exact meTrans (meSymm (by simpa only [Nat.add_zero] using meAdd (meRfl q a) h0))
    (meTrans e (by simpa only [Nat.add_zero] using meAdd (meRfl q b) h0))

theorem choices {q x y : Nat} (hq : 0<q) (hodd : q%2=1) (hx : x<q)
    (hcompat : q%3=0 → x%3=y%3) :
    ∃ i < q, ∃ j < q, ME q (x+i*D+j*E) y := by
  let g := y+q-x
  have hg : q%3=0 → g%3=0 := by
    intro h3
    have e := hcompat h3
    dsimp [g]
    omega
  obtain ⟨z,hz⟩ := scaleGap hodd hg
  let i := z%q
  let j := (q-(i*C)%q)%q
  have hi : i<q := Nat.mod_lt _ hq
  have hj : j<q := Nat.mod_lt _ hq
  have hsum : ME q (j+i*C) 0 := by
    have h := meAdd (meMod q (q-(i*C)%q)) (meSymm (meMod q (i*C)))
    rw [show q-(i*C)%q+(i*C)%q=q by have := Nat.mod_lt (i*C) hq; omega] at h
    exact meTrans h (by unfold ME; simp)
  have hz' : ME q (i*(3*2^29)) g := meTrans (meMul (meMod q z) (meRfl _ _)) hz
  have he : D = C*E + 3*2^29 := exact_constants.2.2.2.2.2.2.1
  have ht : ME q (i*D+j*E) g := by
    rw [he,Nat.mul_add,show i*(C*E) + i*(3*2^29) + j*E =
        i*(3*2^29) + (j+i*C)*E by rw [Nat.add_mul]; ac_rfl]
    simpa only [Nat.zero_mul,Nat.add_zero] using meAdd hz' (meMul hsum (meRfl q E))
  have hh : x+g=y+q := by dsimp [g]; omega
  refine ⟨i,hi,j,hj,?_⟩
  rw [Nat.add_assoc]
  exact meTrans (meAdd (meRfl q x) ht) (by rw [hh]; simpa only [Nat.mul_one] using meMultiple q 1 y)

#print axioms choices


private theorem subset_len {xs ys : List Nat} (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∈ ys := hs List.mem_cons_self
    have hh : as ⊆ ys.erase a := by
      intro x hx
      have hne : x ≠ a := by
        intro e
        exact hn.1 (e ▸ hx)
      rw [List.mem_erase_of_ne hne]
      exact hs (List.mem_cons_of_mem _ hx)
    have hle := ih hn.2 hh
    rw [List.length_erase_of_mem ha] at hle
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem cancelPow {q k a b : Nat} (hodd : q%2=1) (h : ME q (a*2^k) (b*2^k)) :
    ME q a b := by
  have hi : ME q (2^k * i2 q^k) 1 := by
    simpa only [Nat.mul_pow,Nat.one_pow] using mePow (inv2 hodd) k
  have hh := meMul h (meRfl q (i2 q^k))
  rw [Nat.mul_assoc,Nat.mul_assoc] at hh
  exact meTrans (meSymm (by simpa only [Nat.mul_one] using meMul (meRfl q a) hi))
    (meTrans hh (by simpa only [Nat.mul_one] using meMul (meRfl q b) hi))

theorem pow_order {q : Nat} (hq : 0 < q) (hodd : q%2=1) :
    ∃ k, 0<k ∧ k≤q ∧ ME q (2^k) 1 := by
  classical
  apply Classical.byContradiction
  intro H
  let L := (List.range (q+1)).map (fun i => 2^i%q)
  have hdiff : ∀ (i j : Nat), i < j → j ≤ q → ¬ ME q (2^i) (2^j) := by
    intro i j lij hj eq
    apply H
    refine ⟨j-i,by omega,by omega,?_⟩
    have hh : ME q (1 * 2^i) (2^(j-i)*2^i) := by
      rw [Nat.one_mul,←Nat.pow_add,show j-i+i=j by omega]
      exact eq
    exact meSymm (cancelPow hodd hh)
  have hnd : L.Nodup := by
    change ((List.range (q+1)).map (fun i => 2^i%q)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    have ltPair := List.pairwise_lt_range (n := q+1)
    apply List.Pairwise.imp_of_mem (l := List.range (q+1)) ?_ ltPair
    intro i j _ hj lij
    exact hdiff i j lij (by have := List.mem_range.mp hj; omega)
  have hsub : L ⊆ List.range q := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ hq)
  have hh := subset_len hnd hsub
  simp [L] at hh
  omega

theorem neutral_lengths {q h : Nat} (hh : ME q (2^h) 1) (m : Nat) :
    ME q (2^(m*h)) 1 := by
  rw [Nat.mul_comm m h,Nat.pow_mul]
  simpa only [Nat.one_pow] using mePow hh m

#print axioms neutral_lengths
#print axioms pow_order
end OddUlamCandidate
