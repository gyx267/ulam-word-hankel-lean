import OddSwitchArithmetic
namespace OddUlamCandidate

abbrev Bits := List Bool
def readBits (s : String) : Bits := s.toList.map (· == '1')
def bit (b : Bool) := if b then 1 else 0
def value : Bits → Nat
  | [] => 0
  | b::w => bit b * 2^w.length + value w

def rep (w : Bits) : Nat → Bits
  | 0 => []
  | n+1 => w ++ rep w n

theorem valAppend (u v : Bits) : value (u++v) = value u * 2^v.length + value v := by
  induction u with
  | nil => simp [value]
  | cons b u ih =>
    simp only [List.cons_append,value,List.length_append,ih,Nat.pow_add,Nat.add_mul,
      Nat.mul_assoc,Nat.add_assoc]

theorem repLen (w : Bits) (n : Nat) : (rep w n).length = n*w.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,ih,Nat.succ_mul,Nat.add_comm]

def applyBits (x : Nat) (w : Bits) := x*2^w.length+value w

theorem applyAppend (u v : Bits) (x : Nat) :
    applyBits x (u++v) = applyBits (applyBits x u) v := by
  simp only [applyBits,List.length_append,valAppend,Nat.pow_add,Nat.add_mul,
     Nat.mul_assoc,Nat.add_assoc]

theorem applyCongr {q x y : Nat} (h : ME q x y) (w : Bits) :
    ME q (applyBits x w) (applyBits y w) :=
  meAdd (meMul h (meRfl _ _)) (meRfl _ _)

theorem translate {q : Nat} (w : Bits) (h : ME q (2^w.length) 1) (x : Nat) :
    ME q (applyBits x w) (x+value w) := by
  simpa only [applyBits,Nat.mul_one] using meAdd (meMul (meRfl q x) h) (meRfl q (value w))

theorem translateRep {q : Nat} (w : Bits) (h : ME q (2^w.length) 1) (x n : Nat) :
    ME q (applyBits x (rep w n)) (x+n*value w) := by
  induction n generalizing x with
  | zero => simpa [applyBits,value,rep] using meRfl q x
  | succ n ih =>
    rw [rep,applyAppend,Nat.succ_mul]
    have H := meTrans (applyCongr (translate w h x) (rep w n)) (ih (x+value w))
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

def xa : Bits := rep (readBits a) 8
def ya : Bits := rep (readBits b) 3
def xb : Bits := readBits a ++ readBits b
def yb : Bits := readBits b ++ readBits a
theorem boolConstants :
    xa.length = 96 ∧ ya.length = 96 ∧ xb.length = 44 ∧ yb.length = 44 ∧
    value xa = value ya+D ∧ value xb = value yb+E := by decide +kernel

def super (h : Nat) (p w : Bits) := rep p (h-1) ++ w
theorem superLen {p w : Bits} (he : p.length=w.length) (h : Nat) (hh : 0<h) :
    (super h p w).length = h*p.length := by
  simp only [super,List.length_append,repLen,←he]
  calc
    _ = ((h-1)+1)*p.length := by rw [Nat.add_mul,Nat.one_mul]
    _ = _ := by rw [show h-1+1=h by omega]

theorem superDiff {p w : Bits} {d : Nat} (he : p.length=w.length)
    (hd : value w=value p+d) (h : Nat) :
    value (super h p w) = value (super h p p)+d := by
  simp only [super,valAppend]
  rw [←he,hd,Nat.add_assoc]

def group (h slots k : Nat) (p w : Bits) :=
  rep (super h p w) k ++ rep (super h p p) (slots-k)

theorem groupLen {p w : Bits} (he : p.length=w.length) {h s k : Nat} (hh : 0<h)
    (hk : k≤s) : (group h s k p w).length = s*(h*p.length) := by
  simp only [group,List.length_append,repLen,superLen he h hh,superLen rfl h hh]
  rw [←Nat.add_mul,show k+(s-k)=s by omega]

theorem groupEffect {q h s k d : Nat} (hh : 0<h) (hn : ME q (2^h) 1)
    {p w : Bits} (he : p.length=w.length) (hd : value w=value p+d) (hk : k≤s) (x : Nat) :
    ME q (applyBits x (group h s k p w)) (x+s*value (super h p p)+k*d) := by
  have hp : ME q (2^(super h p p).length) 1 := by
    rw [superLen rfl h hh,Nat.mul_comm]
    exact neutral_lengths hn _
  have hw : ME q (2^(super h p w).length) 1 := by
    rw [superLen he h hh,Nat.mul_comm]
    exact neutral_lengths hn _
  rw [group,applyAppend]
  have hm := meTrans (applyCongr (translateRep _ hw x k) _)
      (translateRep _ hp (x+k*value (super h p w)) (s-k))
  rw [superDiff he hd,Nat.mul_add] at hm
  have eq : x+(k*value (super h p p)+k*d)+(s-k)*value (super h p p) =
      x+s*value (super h p p)+k*d := by
    calc
      _ = x+(k+(s-k))*value (super h p p)+k*d := by rw [Nat.add_mul]; ac_rfl
      _ = _ := by rw [show k+(s-k)=s by omega]
  rwa [eq] at hm


def switches (q h i j : Nat) :=
  group h (q-1) i ya xa ++ group h (q-1) j yb xb

def baseShift (q h x : Nat) :=
  x+(q-1)*value (super h ya ya)+(q-1)*value (super h yb yb)

theorem switchLen {q h i j : Nat} (hq : 0<q) (hh : 0<h) (hi : i<q) (hj : j<q) :
    (switches q h i j).length = (q-1)*(h*140) := by
  unfold switches
  rw [List.length_append,
    groupLen (boolConstants.2.1.trans boolConstants.1.symm) hh (by omega),
    groupLen (boolConstants.2.2.2.1.trans boolConstants.2.2.1.symm) hh (by omega)]
  rw [boolConstants.2.1,boolConstants.2.2.2.1,←Nat.mul_add,←Nat.mul_add]

theorem switchEffect {q h i j : Nat} (hh : 0<h) (hn : ME q (2^h) 1)
    (hi : i≤q-1) (hj : j≤q-1) (x : Nat) :
    ME q (applyBits x (switches q h i j)) (baseShift q h x+i*D+j*E) := by
  have hA := groupEffect hh hn (boolConstants.2.1.trans boolConstants.1.symm)
    boolConstants.2.2.2.2.1 hi x
  have hB := groupEffect hh hn (boolConstants.2.2.2.1.trans boolConstants.2.2.1.symm)
    boolConstants.2.2.2.2.2 hj (x+(q-1)*value (super h ya ya)+i*D)
  rw [switches,applyAppend]
  have h := meTrans (applyCongr hA _) hB
  simpa only [baseShift,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem realizeSwitch {q h x y : Nat} (hq : 0<q) (hodd : q%2=1) (hh : 0<h)
    (hn : ME q (2^h) 1) (hc : q%3=0 → baseShift q h x %3=y%3) :
    ∃ i<q, ∃ j<q, ME q (applyBits x (switches q h i j)) y := by
  have hc' : q%3=0 → (baseShift q h x %q)%3=y%3 := by
    intro H
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero H
    rw [Nat.mod_mod_of_dvd _ hd]
    exact hc H
  obtain ⟨i,hi,j,hj,hs⟩ := choices hq hodd (Nat.mod_lt (baseShift q h x) hq) hc'
  refine ⟨i,hi,j,hj,meTrans (switchEffect hh hn (by omega) (by omega) x) ?_⟩
  exact meTrans (meAdd (meAdd (meSymm (meMod q _)) (meRfl q (i*D))) (meRfl q (j*E))) hs

#print axioms realizeSwitch
#print axioms boolConstants
#print axioms groupEffect

theorem inverseTail {q : Nat} (hq : 0<q) (ho : q%2=1) (w : Bits) (r : Nat) :
    ∃ y<q, ME q (applyBits y w) r := by
  let v := value w % q
  let g := r+q-v
  let z := g*(i2 q)^w.length
  let y := z%q
  have hv : v<q := Nat.mod_lt _ hq
  have hp : ME q ((i2 q)^w.length * 2^w.length) 1 := by
    simpa only [Nat.mul_pow,Nat.one_pow,Nat.mul_comm] using mePow (inv2 ho) w.length
  have H := meMul (meRfl q g) hp
  rw [←Nat.mul_assoc,Nat.mul_one] at H
  have H' := meTrans (meMul (meMod q z) (meRfl q (2^w.length))) H
  refine ⟨y,Nat.mod_lt _ hq,meTrans (meAdd H' (meSymm (meMod q (value w)))) ?_⟩
  have hg : g+v=r+q := by dsimp [g]; omega
  rw [hg]
  simpa only [Nat.mul_one] using meMultiple q 1 r

theorem modProject {q d a b : Nat} (h : ME q a b) (hd : d ∣ q) : ME d a b := by
  unfold ME at *
  rw [←Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd _ hd]

theorem tailCancel {q a b : Nat} (hq : 0<q) (ho : q%2=1) (w : Bits)
    (h : ME q (applyBits a w) (applyBits b w)) : ME q a b :=
  cancelPow ho (cancelAdd hq h)

#print axioms inverseTail
#print axioms tailCancel

private theorem modZeroAppend {u v : Bits} (hu : ME 3 (value u) 0)
    (hv : ME 3 (value v) 0) : ME 3 (value (u++v)) 0 := by
  rw [valAppend]
  simpa only [Nat.zero_mul,Nat.zero_add] using meAdd (meMul hu (meRfl 3 _)) hv

private theorem modZeroRep {w : Bits} (hw : ME 3 (value w) 0) (n : Nat) :
    ME 3 (value (rep w n)) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact modZeroAppend hw ih

theorem defaultShift3 {q h x : Nat} (hx : ME 3 x 2) : ME 3 (baseShift q h x) 2 := by
  have ha : ME 3 (value (super h ya ya)) 0 :=
    modZeroAppend (modZeroRep (by unfold ME; decide +kernel) _) (by unfold ME; decide +kernel)
  have hb : ME 3 (value (super h yb yb)) 0 :=
    modZeroAppend (modZeroRep (by unfold ME; decide +kernel) _) (by unfold ME; decide +kernel)
  simpa only [baseShift,Nat.mul_zero,Nat.add_zero] using
    meAdd (meAdd hx (meMul (meRfl 3 (q-1)) ha)) (meMul (meRfl 3 (q-1)) hb)

theorem reachThroughTail {q h x r : Nat} (hq : 0<q) (ho : q%2=1) (hh : 0<h)
    (hn : ME q (2^h) 1) (w : Bits)
    (compat : q%3=0 → ME 3 x 2 ∧ ME 3 (applyBits 2 w) r) :
    ∃ (i : Nat), i<q ∧ ∃ j<q, ME q (applyBits x (switches q h i j ++ w)) r := by
  obtain ⟨y,_,hy⟩ := inverseTail hq ho w r
  have H : q%3=0 → baseShift q h x %3=y%3 := by
    intro H3
    obtain ⟨hx,hw⟩ := compat H3
    have hm := modProject hy (Nat.dvd_of_mod_eq_zero H3)
    have hc := tailCancel (by decide : 0<3) (by decide : 3%2=1) w (meTrans hm (meSymm hw))
    exact meTrans (defaultShift3 hx) (meSymm hc)
  obtain ⟨i,hi,j,hj,hw⟩ := realizeSwitch hq ho hh hn H
  exact ⟨i,hi,j,hj,by rw [applyAppend]; exact meTrans (applyCongr hw w) hy⟩

#print axioms reachThroughTail
end OddUlamCandidate
