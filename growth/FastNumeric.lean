import UlamTruthPacked
namespace UlamGrowth

theorem length_wordOfBits (n v : Nat) : (wordOfBits n v).length = n := by simp [wordOfBits]

theorem take_wordOfBits (n v t : Nat) (ht : t ≤ n) :
    (wordOfBits n v).take t = wordOfBits t (v >>> (n-t)) := by
  apply List.ext_getElem
  · simp [length_wordOfBits,Nat.min_eq_left ht]
  · intro i hi hj
    simp [wordOfBits,Nat.testBit_shiftRight]
    congr 1
    simp [wordOfBits] at hj
    omega

theorem drop_wordOfBits (n v t : Nat) (ht : t ≤ n) :
    (wordOfBits n v).drop t = wordOfBits (n-t) (v % (2^(n-t))) := by
  apply List.ext_getElem
  · simp [length_wordOfBits]
  · intro i hi hj
    have hj' : i < n-t := by simpa [length_wordOfBits] using hj
    simp only [wordOfBits,List.getElem_drop,List.getElem_map,List.getElem_range,
      Nat.testBit_mod_two_pow]
    simp only [decide_eq_true (by omega : n-t-1-i < n-t),Bool.true_and]
    congr 1
    omega

def ptr (i k : Nat) : Nat × Nat :=
  let pair := ((lookupBase i).packed >>> (28*k)) % (2^28)
  (pair >>> 14, pair % (2^14))

theorem row_ptr (i k : Nat) (hk : k < (lookupBase i).len-1) :
    (lookupRow i).cuts[k]! = ptr i k := by
  simp [lookupRow,ptr]
  rw [List.getElem?_eq_getElem (by simpa),List.getElem_range]
  rfl

def numCut (i k : Nat) : Bool :=
  let r := lookupBase i
  let (a,b) := ptr i k
  let p := lookupBase a
  let q := lookupBase b
  decide (a<i ∧ b<i) &&
    decide (p.len = r.len-(k+1) ∧ p.bits = r.bits >>> (k+1)) &&
    decide (q.len = k+1 ∧ q.bits = r.bits%(2^(k+1)))

def numResult (i k : Nat) : Bool :=
  let (a,b) := ptr i k
  let p := lookupBase a
  let q := lookupBase b
  p.yes && q.yes && decide (p.len ≠ q.len ∨ p.bits ≠ q.bits)

def numCheck (i : Nat) : Bool :=
  let r := lookupBase i
  let ks := List.range (r.len-1)
  decide (r.bits < 2^r.len) && ks.all (numCut i) &&
    (r.yes == (r.len == 1 || (ks.countP (numResult i) == 1)))

theorem wordOfBits_inj {n m x y : Nat} (hx : x < 2^n) (hy : y < 2^m)
    (h : wordOfBits n x = wordOfBits m y) : n = m ∧ x = y := by
  have hnm : n = m := by
    simpa [length_wordOfBits] using congrArg List.length h
  subst m
  refine ⟨rfl,Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i < n
  · have hp := congrArg (fun w : Word => w[n-1-i]?) h
    have hb : n-1-i < n := by omega
    change (wordOfBits n x)[n-1-i]? = (wordOfBits n y)[n-1-i]? at hp
    rw [List.getElem?_eq_getElem (by simpa [length_wordOfBits]),
        List.getElem?_eq_getElem (by simpa [length_wordOfBits])] at hp
    simp only [wordOfBits,List.getElem_map,List.getElem_range,Option.some.injEq] at hp
    rwa [show n-1-(n-1-i)=i by omega] at hp
  · have hpow : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega : x < 2^i),Nat.testBit_lt_two_pow (by omega : y < 2^i)]

theorem numCheck_sound
    (h : ∀ i < truthSize, numCheck i = true) (i : Nat) (hi : i < truthSize) :
    checkTruth lookupRow i = true := by
  have hc := h i hi
  let r := lookupBase i
  let ks := List.range (r.len-1)
  change (decide (r.bits < 2^r.len) && ks.all (numCut i) &&
    (r.yes == (r.len == 1 || (ks.countP (numResult i) == 1)))) = true at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  have hks : List.range ((lookupRow i).word.length-1) = ks := by
    change List.range ((wordOfBits r.len r.bits).length-1) = _
    simp [length_wordOfBits,ks]
  have hcut (j : Nat) (hj : j ∈ ks) : checkCut lookupRow i j = true := by
    have hj' : j < r.len-1 := List.mem_range.mp hj
    have hd := List.all_eq_true.mp hc.1.2 j hj
    let t := r.len-(j+1)
    let a := (ptr i j).1
    let b := (ptr i j).2
    let p := lookupBase a
    let q := lookupBase b
    change (decide (a<i ∧ b<i) && decide (p.len=t ∧ p.bits = r.bits >>> (j+1))
      && decide (q.len=j+1 ∧ q.bits=r.bits % (2^(j+1)))) = true at hd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hd
    unfold checkCut
    dsimp only
    have hptr := row_ptr i j hj'
    change (lookupRow i).cuts.get!Internal j = ptr i j at hptr
    rw [hptr]
    change (decide (a<i ∧ b<i) && decide (wordOfBits p.len p.bits = (wordOfBits r.len r.bits).take ( (wordOfBits r.len r.bits).length-(j+1))) &&
      decide (wordOfBits q.len q.bits = (wordOfBits r.len r.bits).drop ((wordOfBits r.len r.bits).length-(j+1)))) = true
    simp only [length_wordOfBits,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hd.1.1,?_⟩,?_⟩
    · rw [hd.1.2.1,hd.1.2.2,take_wordOfBits _ _ _ (by omega)]
      rw [show r.len-(r.len-(j+1))=j+1 by omega]
    · rw [hd.2.1,hd.2.2,drop_wordOfBits _ _ _ (by omega)]
      rw [show r.len-(r.len-(j+1))=j+1 by omega]
  have hcount : ks.countP (cutResult lookupRow (lookupRow i)) = ks.countP (numResult i) := by
    apply List.countP_congr
    intro j hj
    have hj' : j < r.len-1 := List.mem_range.mp hj
    have hd := List.all_eq_true.mp hc.1.2 j hj
    let a := (ptr i j).1
    let b := (ptr i j).2
    let p := lookupBase a
    let q := lookupBase b
    have hab : a<i ∧ b<i := by
      apply of_decide_eq_true
      have hh := hd
      dsimp [numCut] at hh
      simp only [Bool.and_eq_true] at hh
      exact hh.1.1
    have hpa := h a (by omega)
    have hqa := h b (by omega)
    unfold numCheck at hpa hqa
    simp only [Bool.and_eq_true] at hpa hqa
    have hp := hpa.1.1
    have hq := hqa.1.1
    have hp' : p.bits < 2^p.len := of_decide_eq_true hp
    have hq' : q.bits < 2^q.len := of_decide_eq_true hq
    unfold cutResult
    dsimp only
    have hptr := row_ptr i j hj'
    change (lookupRow i).cuts.get!Internal j = ptr i j at hptr
    rw [hptr]
    change (decide (wordOfBits p.len p.bits ≠ wordOfBits q.len q.bits) &&
      p.yes && q.yes) = true ↔
      (p.yes && q.yes && decide (p.len ≠ q.len ∨ p.bits ≠ q.bits)) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hne,hpV⟩,hqV⟩
      refine ⟨⟨hpV,hqV⟩,?_⟩
      by_cases hl : p.len = q.len
      · right
        intro hb
        exact hne (by rw [hl,hb])
      · exact Or.inl hl
    · rintro ⟨⟨hpV,hqV⟩,hne⟩
      refine ⟨⟨?_,hpV⟩,hqV⟩
      intro hwords
      obtain ⟨hl,hb⟩ := wordOfBits_inj hp' hq' hwords
      exact hne.elim (fun x => x hl) (fun x => x hb)
  unfold checkTruth
  dsimp only
  rw [hks,hcount]
  simp only [Bool.and_eq_true,beq_iff_eq]
  refine ⟨List.all_eq_true.mpr hcut,?_⟩
  change r.yes = ((wordOfBits r.len r.bits).length == 1 || ks.countP (numResult i) == 1)
  simpa only [length_wordOfBits] using hc.2

#print axioms numCheck_sound

end UlamGrowth

