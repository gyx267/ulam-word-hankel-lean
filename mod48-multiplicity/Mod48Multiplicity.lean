
import Mod48Surjectivity
namespace UlamMod48Multiplicity
open ModularRecursion ModularWordArithmetic LoopOccupancy UlamMod48
set_option maxHeartbeats 0

def block (b : Bool) : List Bool := if b then A++B else B++A

theorem block_length (b : Bool) : (block b).length=44 := by
  cases b <;> decide +kernel

theorem block_mod3 (b : Bool) : bin (block b)%3=0 := by
  cases b <;> decide +kernel

theorem block_injective {a b : Bool} (h : block a=block b) : a=b := by
  have hne : block false ≠ block true := by decide +kernel
  cases a <;> cases b
  · rfl
  · exact False.elim (hne h)
  · exact False.elim (hne h.symm)
  · rfl

theorem block_valid (b : Bool) : Safe (S++block b) ∧ memoryState (S++block b)=memoryState S := by
  cases b
  · have h := transfer_append (S++B) S A (by decide +kernel) (by decide +kernel) loopB_safe loopB_state loopA_safe
    exact ⟨by simpa [block,List.append_assoc] using h.1,by simpa [block,List.append_assoc] using h.2.trans loopA_state⟩
  · have h := transfer_append (S++A) S B (by decide +kernel) (by decide +kernel) loopA_safe loopA_state loopB_safe
    exact ⟨by simpa [block,List.append_assoc] using h.1,by simpa [block,List.append_assoc] using h.2.trans loopB_state⟩

def encode : List Bool → List Bool
  | [] => []
  | b::bs => block b ++ encode bs

theorem encode_length (bs : List Bool) : (encode bs).length=44*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,block_length,ih,Nat.mul_succ,Nat.add_comm]

theorem encode_mod3 (bs : List Bool) : bin (encode bs)%3=0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [encode,append_mod3,block_mod3,ih]; simp

theorem take_block (b : Bool) (t : List Bool) : (block b++t).take 44=block b := by
  rw [← block_length b,List.take_left]

theorem encode_injective (u v : List Bool) (h : encode u=encode v) : u=v := by
  induction u generalizing v with
  | nil =>
    have he := congrArg List.length h
    simp [encode_length] at he
    exact (List.length_eq_zero_iff.mp (by omega : v.length=0)).symm
  | cons u0 u ih =>
    cases v with
    | nil =>
      have he := congrArg List.length h
      simp [encode_length] at he
      omega
    | cons v0 v =>
      change block u0++encode u=block v0++encode v at h
      have h0 : block u0=block v0 := by
        have hp := congrArg (List.take 44) h
        simpa only [take_block] using hp
      have hb := block_injective h0
      subst v0
      have ht := ih v (List.append_cancel_left h)
      rw [ht]

theorem encode_valid (bs u : List Bool) (hu : 20≤u.length)
    (hS : Safe u) (hM : memoryState u=memoryState S) :
    Safe (u++encode bs) ∧ memoryState (u++encode bs)=memoryState S := by
  induction bs generalizing u with
  | nil => simpa [encode] using And.intro hS hM
  | cons b bs ih =>
    obtain ⟨hs,hm⟩ := block_valid b
    obtain ⟨hU,hUM⟩ := transfer_append u S (block b) hu (by decide +kernel) hS hM hs
    have hL : 20≤(u++block b).length := by simp; omega
    simpa [encode,List.append_assoc] using ih (u++block b) hL hU (hUM.trans hm)

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allBits k).map (false::·) ++ (allBits k).map (true::·)

theorem count_bits (k : Nat) : (allBits k).length=2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [allBits,ih,Nat.pow_succ,Nat.mul_two]

theorem bits_length {bs : List Bool} {k : Nat} (h : bs∈allBits k) : bs.length=k := by
  induction k generalizing bs with
  | zero => simpa [allBits] using h
  | succ k ih =>
    simp only [allBits,List.mem_append,List.mem_map] at h
    rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> simp [ih hv]

theorem bits_nodup (k : Nat) : (allBits k).Nodup := by
  induction k with
  | zero => simp [allBits]
  | succ k ih =>
    change List.Pairwise (· ≠ ·)
      ((allBits k).map (false::·) ++ (allBits k).map (true::·))
    rw [List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro a b hn he; exact hn (List.cons.inj he).2) ih
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro a b hn he; exact hn (List.cons.inj he).2) ih
    · intro a ha b hb h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
      cases h

theorem family_nodup (k : Nat) (f : List Bool → List Bool)
    (hf : ∀ {c d}, f c=f d → c=d) : ((allBits k).map f).Nodup := by
  change List.Pairwise (· ≠ ·) ((allBits k).map f)
  rw [List.pairwise_map]
  exact List.Pairwise.imp (by intro c d hn he; exact hn (hf he)) (bits_nodup k)

theorem raw_family (n r k : Nat) (hn : 114+44*k≤n) (hr : r<3) (e : List Bool)
    (hEL : e.length≤20) (hES : Safe (S++e)) (hEA : prefixBit (S++e) 0=true) :
    ∃ f : List Bool → List Bool, (∀ {c d}, f c=f d → c=d) ∧
      ∀ c, c.length=k → (f c).length=n ∧ recAt (f c) n 0 n=true ∧
        bin (f c)%16=bin (S++e)%16 ∧ bin (f c)%3=r := by
  obtain ⟨b,hb,hbR⟩ := choose_product (2^e.length%3) (bin e%3) r
    (pow_mod3_values e.length) (Nat.mod_lt _ (by decide)) hr
  let a := (n-e.length)%4
  let u := seed a b
  have ha : a<4 := Nat.mod_lt _ (by decide)
  obtain ⟨hU,hUM,hUL,hU3,hUmin,hUmax⟩ := seed_facts a b ha hb
  have hp := represent_padding (n-(u.length+e.length+44*k))
    (by change u.length≤38 at hUmax; omega)
    (by change u.length%4=a at hUL; dsimp [a] at hUL; omega)
  obtain ⟨i,j,hij⟩ := hp
  have ho := copies_valid u S A i hUmin (by decide +kernel) hU hUM loopA_safe loopA_state
  let v := u++copies A i
  have hvlen : 20≤v.length := by change 20≤u.length at hUmin; simp [v]; omega
  have hv := copies_valid v S B j hvlen (by decide +kernel) ho.1 ho.2 loopB_safe loopB_state
  let x := v++copies B j
  have hxlen : 20≤x.length := by simp [x]; omega
  have hA : A.length=12 := by decide +kernel
  have hB : B.length=32 := by decide +kernel
  have hCL : (copies A i).length=2*(6*i) := by rw [copies_length,hA]; omega
  have hDL : (copies B j).length=2*(16*j) := by rw [copies_length,hB]; omega
  have hx3 : bin x%3=b := by
    rw [show x=v++copies B j by rfl,
      append_zero_mod3 _ _ (16*j) hDL (copies_zero_mod3 B j 16 (by decide +kernel) (by decide +kernel)),
      show v=u++copies A i by rfl,
      append_zero_mod3 _ _ (6*i) hCL (copies_zero_mod3 A i 6 (by decide +kernel) (by decide +kernel))]
    exact hU3
  refine ⟨fun c => (x++encode c)++e,?_ ,?_⟩
  · intro c d he
    exact encode_injective _ _ (List.append_cancel_left (List.append_cancel_right he))
  · intro c hc
    obtain ⟨hY,hYM⟩ := encode_valid c x hxlen hv.1 hv.2
    let y := x++encode c
    have hylen : 20≤y.length := by simp [y]; omega
    obtain ⟨_,hwM⟩ := transfer_accept y S e hylen (by decide +kernel) hY hYM hES hEA
    have hwL : (y++e).length=n := by
      simp only [y,x,v,List.length_append,copies_length,hA,hB,encode_length,hc]
      change u.length≤38 at hUmax
      omega
    have hy3 : bin y%3=b := by
      rw [show y=x++encode c by rfl,
        append_zero_mod3 _ _ (22*c.length) (by rw [encode_length]; omega) (encode_mod3 c),hx3]
    have hAccept : recAt (y++e) n 0 n=true := by
      unfold prefixBit at hwM
      rwa [Nat.sub_zero,hwL] at hwM
    refine ⟨hwL,hAccept,
      same_end_mod16 y S e hylen (by decide +kernel) (congrArg Prod.fst hYM),?_⟩
    rw [append_mod3,hy3,hbR]

/-- A collision-free list of exactly the stated number of witnesses in each residue.
This is an absolute lower bound, not a bound on normalized residue frequencies. -/
theorem mod48_multiplicity_budget (n r k : Nat) (hk : 114+44*k≤n) (hr : r<48) :
    ∃ ws : List (List Bool), ws.Nodup ∧ ws.length=2^k ∧
      ∀ w∈ws, w.length=n ∧ recAt w n 0 n=true ∧ bin w%48=r := by
  let r16 := r%16
  let r3 := r%3
  have hr16 : r16<16 := Nat.mod_lt _ (by decide)
  have hr3 : r3<3 := Nat.mod_lt _ (by decide)
  obtain ⟨e,hE,hES,hEA,h2⟩ := ending_facts r16 hr16
  rcases h2 with h2|h2
  · obtain ⟨f,hf,hw⟩ := raw_family n r3 k hk hr3 e hE hES hEA
    refine ⟨(allBits k).map f,family_nodup k f hf,by simp [count_bits],?_⟩
    intro w hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl,ha,hm16,hm3⟩ := hw c (bits_length hc)
    exact ⟨hl,ha,crt48 (bin (f c)) r hr (hm16.trans h2) hm3⟩
  · obtain ⟨c,hc,hC⟩ := choose_comp3 (2^n%3) r3 (pow_mod3_values n) hr3
    obtain ⟨f,hf,hw⟩ := raw_family n c k hk hc e hE hES hEA
    let g := fun u => ModularWordArithmetic.flip (f u)
    have hg : ∀ {u v}, g u=g v → u=v := by
      intro u v he
      have hh := congrArg ModularWordArithmetic.flip he
      apply hf
      simpa only [g,flip_involution] using hh
    refine ⟨(allBits k).map g,family_nodup k g hg,by simp [count_bits],?_⟩
    intro w hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hL,hM,hm16,hm3⟩ := hw u (bits_length hu)
    have hLF : (g u).length=n := by simpa [g,ModularWordArithmetic.flip] using hL
    have hF16 := flipped_mod16 (f u) (by omega) r16 hr16 (hm16.trans h2)
    have hF3 := flipped_mod3 (f u) r3 c hr3 hm3 (by rwa [hL])
    exact ⟨hLF,by simpa only [g,rec_flip] using hM,crt48 (bin (g u)) r hr hF16 hF3⟩

theorem mod48_multiplicity (n r : Nat) (hn : 114≤n) (hr : r<48) :
    ∃ ws : List (List Bool), ws.Nodup ∧ ws.length=2^((n-114)/44) ∧
      ∀ w∈ws, w.length=n ∧ recAt w n 0 n=true ∧ bin w%48=r :=
  mod48_multiplicity_budget n r ((n-114)/44) (by omega) hr

theorem mod48_multiplicity96 (n r : Nat) (hn : 114≤n) (hr : r<48) :
    ∃ ws : List (List Bool), ws.Nodup ∧ ws.length=2^((n-114)/96) ∧
      ∀ w∈ws, w.length=n ∧ recAt w n 0 n=true ∧ bin w%48=r :=
  mod48_multiplicity_budget n r ((n-114)/96) (by omega) hr

#print axioms mod48_multiplicity_budget
#print axioms mod48_multiplicity
#print axioms mod48_multiplicity96
end UlamMod48Multiplicity

