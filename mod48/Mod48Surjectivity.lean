import LoopOccupancy
import LoopA
import LoopB
import Seed00
import Seed01
import Seed02
import Seed10
import Seed11
import Seed12
import Seed20
import Seed21
import Seed22
import Seed30
import Seed31
import Seed32
import End0
import End1
import End2
import End3
import End4
import End5
import End6
import End7
namespace UlamMod48
open ModularRecursion ModularWordArithmetic LoopOccupancy
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def bits (x : String) : List Bool := x.toList.map (· == '1')
def S : List Bool := Ulam48.Seed12.word
def A : List Bool := bits "110100110010"
def B : List Bool := bits "11010010110100110010110100110010"

theorem loopA_safe : Safe (S++A) := by
  rw [show S++A=Ulam48.LoopA.word by decide +kernel]
  exact Ulam48.LoopA.literal_safe_tail

theorem loopB_safe : Safe (S++B) := by
  rw [show S++B=Ulam48.LoopB.word by decide +kernel]
  exact Ulam48.LoopB.literal_safe_tail

theorem loopA_state : memoryState (S++A) = memoryState S := by
  rw [show S++A=Ulam48.LoopA.word by decide +kernel]
  exact Ulam48.LoopA.exact_state.trans Ulam48.Seed12.exact_state.symm

theorem loopB_state : memoryState (S++B) = memoryState S := by
  rw [show S++B=Ulam48.LoopB.word by decide +kernel]
  exact Ulam48.LoopB.exact_state.trans Ulam48.Seed12.exact_state.symm

def seed : Nat → Nat → List Bool
  | 0, 0 => Ulam48.Seed00.word
  | 0, 1 => Ulam48.Seed01.word
  | 0, 2 => Ulam48.Seed02.word
  | 1, 0 => Ulam48.Seed10.word
  | 1, 1 => Ulam48.Seed11.word
  | 1, 2 => Ulam48.Seed12.word
  | 2, 0 => Ulam48.Seed20.word
  | 2, 1 => Ulam48.Seed21.word
  | 2, 2 => Ulam48.Seed22.word
  | 3, 0 => Ulam48.Seed30.word
  | 3, 1 => Ulam48.Seed31.word
  | 3, 2 => Ulam48.Seed32.word
  | _, _ => []

theorem seed_facts (a b : Nat) (ha : a<4) (hb : b<3) :
    Safe (seed a b) ∧ memoryState (seed a b) = memoryState S ∧
    (seed a b).length%4=a ∧ bin (seed a b)%3=b ∧ 20≤(seed a b).length ∧ (seed a b).length≤38 := by
  have hA : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have hB : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hA with rfl|rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl
  · exact ⟨Ulam48.Seed00.literal_safe_tail,Ulam48.Seed00.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed01.literal_safe_tail,Ulam48.Seed01.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed02.literal_safe_tail,Ulam48.Seed02.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed10.literal_safe_tail,Ulam48.Seed10.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed11.literal_safe_tail,Ulam48.Seed11.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed12.literal_safe_tail,Ulam48.Seed12.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed20.literal_safe_tail,Ulam48.Seed20.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed21.literal_safe_tail,Ulam48.Seed21.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed22.literal_safe_tail,Ulam48.Seed22.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed30.literal_safe_tail,Ulam48.Seed30.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed31.literal_safe_tail,Ulam48.Seed31.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨Ulam48.Seed32.literal_safe_tail,Ulam48.Seed32.exact_state.trans Ulam48.Seed12.exact_state.symm, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ending_facts (r : Nat) (hr : r<16) :
    ∃ e : List Bool, e.length≤20 ∧ Safe (S++e) ∧ prefixBit (S++e) 0=true ∧
       (bin (S++e)%16=r ∨ bin (S++e)%16=15-r) := by
  have hR : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 := by omega
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨bits "11010011010010110000",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "11010011010010110000"=Ulam48.End4.word by decide +kernel]
      exact Ulam48.End4.literal_safe_tail
    · rw [show S++bits "11010011010010110000"=Ulam48.End4.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End4.literal_member
  · refine ⟨bits "1101001111011110",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "1101001111011110"=Ulam48.End3.word by decide +kernel]
      exact Ulam48.End3.literal_safe_tail
    · rw [show S++bits "1101001111011110"=Ulam48.End3.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End3.literal_member
  · refine ⟨bits "",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits ""=Ulam48.End0.word by decide +kernel]
      exact Ulam48.End0.literal_safe_tail
    · rw [show S++bits ""=Ulam48.End0.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End0.literal_member
  · refine ⟨bits "11010011010010110011",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "11010011010010110011"=Ulam48.End5.word by decide +kernel]
      exact Ulam48.End5.literal_safe_tail
    · rw [show S++bits "11010011010010110011"=Ulam48.End5.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End5.literal_member
  · refine ⟨bits "110100111011",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "110100111011"=Ulam48.End2.word by decide +kernel]
      exact Ulam48.End2.literal_safe_tail
    · rw [show S++bits "110100111011"=Ulam48.End2.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End2.literal_member
  · refine ⟨bits "1",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "1"=Ulam48.End7.word by decide +kernel]
      exact Ulam48.End7.literal_safe_tail
    · rw [show S++bits "1"=Ulam48.End7.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End7.literal_member
  · refine ⟨bits "11010011010011101001",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "11010011010011101001"=Ulam48.End6.word by decide +kernel]
      exact Ulam48.End6.literal_safe_tail
    · rw [show S++bits "11010011010011101001"=Ulam48.End6.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End6.literal_member
  · refine ⟨bits "110100111000",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "110100111000"=Ulam48.End1.word by decide +kernel]
      exact Ulam48.End1.literal_safe_tail
    · rw [show S++bits "110100111000"=Ulam48.End1.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End1.literal_member
  · refine ⟨bits "110100111000",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "110100111000"=Ulam48.End1.word by decide +kernel]
      exact Ulam48.End1.literal_safe_tail
    · rw [show S++bits "110100111000"=Ulam48.End1.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End1.literal_member
  · refine ⟨bits "11010011010011101001",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "11010011010011101001"=Ulam48.End6.word by decide +kernel]
      exact Ulam48.End6.literal_safe_tail
    · rw [show S++bits "11010011010011101001"=Ulam48.End6.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End6.literal_member
  · refine ⟨bits "1",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "1"=Ulam48.End7.word by decide +kernel]
      exact Ulam48.End7.literal_safe_tail
    · rw [show S++bits "1"=Ulam48.End7.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End7.literal_member
  · refine ⟨bits "110100111011",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "110100111011"=Ulam48.End2.word by decide +kernel]
      exact Ulam48.End2.literal_safe_tail
    · rw [show S++bits "110100111011"=Ulam48.End2.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End2.literal_member
  · refine ⟨bits "11010011010010110011",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "11010011010010110011"=Ulam48.End5.word by decide +kernel]
      exact Ulam48.End5.literal_safe_tail
    · rw [show S++bits "11010011010010110011"=Ulam48.End5.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End5.literal_member
  · refine ⟨bits "",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits ""=Ulam48.End0.word by decide +kernel]
      exact Ulam48.End0.literal_safe_tail
    · rw [show S++bits ""=Ulam48.End0.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End0.literal_member
  · refine ⟨bits "1101001111011110",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "1101001111011110"=Ulam48.End3.word by decide +kernel]
      exact Ulam48.End3.literal_safe_tail
    · rw [show S++bits "1101001111011110"=Ulam48.End3.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End3.literal_member
  · refine ⟨bits "11010011010010110000",by decide +kernel,?_,?_,by decide +kernel⟩
    · rw [show S++bits "11010011010010110000"=Ulam48.End4.word by decide +kernel]
      exact Ulam48.End4.literal_safe_tail
    · rw [show S++bits "11010011010010110000"=Ulam48.End4.word by decide +kernel]
      simpa [prefixBit] using Ulam48.End4.literal_member

theorem raw_word (n r : Nat) (hn : 114≤n) (hr : r<3) (e : List Bool)
    (hEL : e.length≤20) (hES : Safe (S++e)) (hEA : prefixBit (S++e) 0=true) :
    ∃ w : List Bool, w.length=n ∧ prefixBit w 0=true ∧
      bin w%16=bin (S++e)%16 ∧ bin w%3=r := by
  obtain ⟨b,hb,hbR⟩ := choose_product (2^e.length%3) (bin e%3) r
    (pow_mod3_values e.length) (Nat.mod_lt _ (by decide)) hr
  let a := (n-e.length)%4
  let u := seed a b
  have ha : a<4 := Nat.mod_lt _ (by decide)
  obtain ⟨hU,hUM,hUL,hU3,hUmin,hUmax⟩ := seed_facts a b ha hb
  have hp := represent_padding (n-(u.length+e.length)) (by change u.length≤38 at hUmax; omega) (by change u.length%4=a at hUL; dsimp [a] at hUL; omega)
  obtain ⟨i,j,hij⟩ := hp
  have ho := copies_valid u S A i hUmin (by decide +kernel) hU hUM loopA_safe loopA_state
  let v := u++copies A i
  have hvlen : 20≤v.length := by change 20≤u.length at hUmin; simp [v]; omega
  have hv := copies_valid v S B j hvlen (by decide +kernel) ho.1 ho.2 loopB_safe loopB_state
  let x := v++copies B j
  have hxlen : 20≤x.length := by simp [x]; omega
  obtain ⟨_,hwM⟩ := transfer_accept x S e hxlen (by decide +kernel) hv.1 hv.2 hES hEA
  let w := x++e
  have hA : A.length=12 := by decide +kernel
  have hB : B.length=32 := by decide +kernel
  have hCL : (copies A i).length=2*(6*i) := by rw [copies_length,hA]; omega
  have hDL : (copies B j).length=2*(16*j) := by rw [copies_length,hB]; omega
  have hwL : w.length=n := by
    simp only [w,x,v,List.length_append,copies_length,hA,hB]
    change u.length≤38 at hUmax
    omega
  have hx3 : bin x%3=b := by
    rw [show x=v++copies B j by rfl,
      append_zero_mod3 _ _ (16*j) hDL (copies_zero_mod3 B j 16 (by decide +kernel) (by decide +kernel)),
      show v=u++copies A i by rfl,
      append_zero_mod3 _ _ (6*i) hCL (copies_zero_mod3 A i 6 (by decide +kernel) (by decide +kernel))]
    exact hU3
  refine ⟨w,hwL,hwM,same_end_mod16 x S e hxlen (by decide +kernel) (congrArg Prod.fst hv.2),?_⟩
  rw [show w=x++e by rfl,append_mod3,hx3,hbR]

theorem eventual_mod48_surjectivity (n r : Nat) (hn : 114≤n) (hr : r<48) :
    ∃ w : List Bool, w.length=n ∧ recAt w n 0 n=true ∧ bin w%48=r := by
  let r16 := r%16
  let r3 := r%3
  have hr16 : r16<16 := Nat.mod_lt _ (by decide)
  have hr3 : r3<3 := Nat.mod_lt _ (by decide)
  obtain ⟨e,hE,hES,hEA,h2⟩ := ending_facts r16 hr16
  rcases h2 with h2|h2
  · obtain ⟨w,hL,hM,hw16,hw3⟩ := raw_word n r3 hn hr3 e hE hES hEA
    exact ⟨w,hL,by simpa [prefixBit,hL] using hM,
      crt48 (bin w) r hr (hw16.trans h2) hw3⟩
  · obtain ⟨c,hc,hC⟩ := choose_comp3 (2^n%3) r3 (pow_mod3_values n) hr3
    obtain ⟨w,hL,hM,hw16,hw3⟩ := raw_word n c hn hc e hE hES hEA
    have hLF : (flip w).length=n := by simpa [ModularWordArithmetic.flip] using hL
    have hwM : recAt w n 0 n=true := by simpa [prefixBit,hL] using hM
    have hF16 := flipped_mod16 w (by omega) r16 hr16 (hw16.trans h2)
    have hF3 := flipped_mod3 w r3 c hr3 hw3 (by rwa [hL])
    exact ⟨flip w,hLF,by rw [rec_flip,hwM],crt48 (bin (flip w)) r hr hF16 hF3⟩

#print axioms eventual_mod48_surjectivity
end UlamMod48

