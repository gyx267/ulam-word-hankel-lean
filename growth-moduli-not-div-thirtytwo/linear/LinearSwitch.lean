import LinearSubset
import OddSwitchWords
namespace OddUlamCandidate.Linear

inductive Slots (p w : Bits) : Nat → Bits → Prop where
  | nil : Slots p w 0 []
  | ordinary : Slots p w n z → Slots p w (n+1) (p++z)
  | changed : Slots p w n z → Slots p w (n+1) (w++z)

theorem slots_len {p w : Bits} (he : p.length=w.length) {n : Nat} {z : Bits}
    (h : Slots p w n z) : z.length=n*p.length := by
  induction h with
  | nil => simp
  | ordinary h ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  | changed h ih => simp [ih,←he,Nat.succ_mul,Nat.add_comm]

theorem choice_slots_value {p w : Bits} {d q : Nat} (he : p.length=w.length)
    (hd : value w=value p+d) {n c : Nat} (hc : c∈series q p.length n) :
    ∃ z, Slots p w n z ∧ ME q (value z) (value (rep p n)+c*d) := by
  induction n generalizing c with
  | zero =>
    have h : c=0 := by simpa [series] using hc
    exact ⟨[],Slots.nil,by subst c; simp [ME,value,rep]⟩
  | succ n ih =>
    simp only [series,List.mem_append] at hc
    rcases hc with hc|hc
    · obtain ⟨z,hz,hm⟩ := ih hc
      refine ⟨p++z,Slots.ordinary hz,?_⟩
      rw [rep,valAppend,valAppend,slots_len he hz,repLen,Nat.add_assoc]
      exact meAdd (meRfl q _) hm
    · obtain ⟨a,ha,e⟩ := List.mem_map.mp hc
      subst c
      obtain ⟨z,hz,hm⟩ := ih ha
      refine ⟨w++z,Slots.changed hz,?_⟩
      rw [rep,valAppend,valAppend,slots_len he hz,repLen,hd,Nat.add_mul]
      have h0 := meAdd (meRfl q (value p * 2^(n*p.length) + d * 2^(n*p.length))) hm
      have h1 : ME q ((a+2^(p.length*n))%q*d) (a*d+2^(p.length*n)*d) := by
        rw [←Nat.add_mul]
        exact meMul (meMod _ _) (meRfl _ _)
      rw [Nat.mul_comm p.length n] at h1 ⊢
      have h2 := meAdd (meRfl q (value p*2^(n*p.length)+value (rep p n))) h1
      have heq : value p*2^(n*p.length)+d*2^(n*p.length)+(value (rep p n)+a*d)
          = value p*2^(n*p.length)+value (rep p n)+(a*d+2^(n*p.length)*d) := by ac_rfl
      exact meTrans (by simpa only [heq] using h0) (meSymm h2)

theorem choose_slot_input {p w : Bits} {d q : Nat} (he : p.length=w.length)
    (hd : value w=value p+d) {n c : Nat} (hc : c∈series q p.length n) (x : Nat) :
    ∃ z, Slots p w n z ∧ ME q (applyBits x z) (applyBits x (rep p n)+c*d) := by
  obtain ⟨z,hz,hm⟩ := choice_slots_value he hd hc
  refine ⟨z,hz,?_⟩
  simp only [applyBits,slots_len he hz,repLen,Nat.add_assoc]
  exact meAdd (meRfl q _) hm

def plain (q x : Nat) := applyBits (applyBits x (rep ya (q-1))) (rep yb (q-1))

theorem plain_keeps_mod3 {q x : Nat} (hx : ME 3 x 2) : ME 3 (plain q x) 2 := by
  have aa : ME 3 (2^ya.length) 1 := by unfold ME; decide +kernel
  have bb : ME 3 (2^yb.length) 1 := by unfold ME; decide +kernel
  have az : ME 3 (value ya) 0 := by unfold ME; decide +kernel
  have bz : ME 3 (value yb) 0 := by unfold ME; decide +kernel
  have h1 := meTrans (translateRep ya aa x (q-1)) (by
    simpa only [Nat.mul_zero,Nat.add_zero] using meAdd hx (meMul (meRfl 3 (q-1)) az))
  have h2 := meTrans (translateRep yb bb (applyBits x (rep ya (q-1))) (q-1)) (by
    simpa only [Nat.mul_zero,Nat.add_zero] using meAdd h1 (meMul (meRfl 3 (q-1)) bz))
  exact h2

theorem realize {q x y : Nat} (hq : 0<q) (ho : q%2=1)
    (compat : q%3=0 → ME 3 (plain q x) y) :
    ∃ a b, Slots ya xa (q-1) a ∧ Slots yb xb (q-1) b ∧ ME q (applyBits x (a++b)) y := by
  have H : q%3=0 → ME 3 (plain q x%q) y := by
    intro h3
    exact meTrans (modProject (meMod q _) (Nat.dvd_of_mod_eq_zero h3)) (compat h3)
  obtain ⟨i,hi,j,hj,hh⟩ := choices hq ho (Nat.mod_lt (plain q x) hq) H
  let k := (q-1)*yb.length
  let iu := ((i*i2 q^k)%q)
  have hiu : iu<q := Nat.mod_lt _ hq
  have huv : ME q (iu*2^k) i := by
    have hinv : ME q (2^k*i2 q^k) 1 := by
      simpa only [Nat.mul_pow,Nat.one_pow] using mePow (inv2 ho) k
    have hf : ME q ((i*i2 q^k)*2^k) i := by
      rw [Nat.mul_assoc,Nat.mul_comm (i2 q^k)]
      simpa only [Nat.mul_one] using meMul (meRfl q i) hinv
    exact meTrans (meMul (meMod q _) (meRfl q _)) hf
  obtain ⟨a,ha,haval⟩ := choose_slot_input (by decide : ya.length=xa.length)
     boolConstants.2.2.2.2.1 (all_coefficients (ell := ya.length) hq ho hiu) x
  obtain ⟨b,hb,hbval⟩ := choose_slot_input (by decide : yb.length=xb.length)
     boolConstants.2.2.2.2.2 (all_coefficients (ell := yb.length) hq ho hj) (applyBits x a)
  refine ⟨a,b,ha,hb,?_⟩
  rw [applyAppend]
  apply meTrans hbval
  have heff : ME q (applyBits (applyBits x a) (rep yb (q-1)))
      (plain q x + i*D) := by
    have hA := applyCongr haval (rep yb (q-1))
    have e : applyBits (applyBits x (rep ya (q-1)) + iu*D) (rep yb (q-1))
         = plain q x + (iu*2^k)*D := by
      simp only [plain,applyBits,Nat.add_mul,repLen,k]
      ac_rfl
    rw [e] at hA
    exact meTrans hA (meAdd (meRfl q _) (meMul huv (meRfl q _)))
  apply meTrans (meAdd heff (meRfl q _))
  exact meTrans (meAdd (meAdd (meSymm (meMod q _)) (meRfl q _)) (meRfl q _)) hh

theorem linear_through_tail {q x r : Nat} (hq : 0<q) (ho : q%2=1) (w : Bits)
    (compat : q%3=0 → ME 3 x 2 ∧ ME 3 (applyBits 2 w) r) :
    ∃ a b, Slots ya xa (q-1) a ∧ Slots yb xb (q-1) b ∧ ME q (applyBits x ((a++b)++w)) r := by
  obtain ⟨y,_,hy⟩ := inverseTail hq ho w r
  have H : q%3=0 → ME 3 (plain q x) y := by
    intro H3
    obtain ⟨hx,hw⟩ := compat H3
    have hm := modProject hy (Nat.dvd_of_mod_eq_zero H3)
    have hc := tailCancel (by decide : 0<3) (by decide : 3%2=1) w (meTrans hm (meSymm hw))
    exact meTrans (plain_keeps_mod3 hx) (meSymm hc)
  obtain ⟨a,b,ha,hb,hab⟩ := realize hq ho H
  exact ⟨a,b,ha,hb,by rw [applyAppend]; exact meTrans (applyCongr hab w) hy⟩

#print axioms linear_through_tail
end OddUlamCandidate.Linear
