import AltComplement
import AltDefectCore
namespace AltDefect
open UlamGrowth AltLiteralComplement

def bit (s k : Nat) (d : Int) : Bool :=
  Bool.xor (decide ((s+k)%2=1)) (decide ((k:Int)=d))
def word (s n : Nat) (d : Int) : Word := List.ofFn (fun k : Fin n => bit s k d)

@[simp] theorem len (s n : Nat) (d : Int) : (word s n d).length=n := by simp [word]
@[simp] theorem read (s n k : Nat) (d : Int) (h : k<(word s n d).length) :
    (word s n d)[k]=bit s k d := by simp [word]

theorem take_word (s n j:Nat) (d:Int) (hj:j≤n) :
    (word s n d).take j=word s j d := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hj]
  · intro i h₁ h₂
    simp

theorem drop_word (s n j:Nat) (d:Int) :
    (word s n d).drop j=word (s+j) (n-j) (d-(j:Int)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_drop,read,bit]
    congr 1
    · rw [Nat.add_assoc]
    · apply Bool.eq_iff_iff.mpr
      simp; omega

theorem outside_word (s n:Nat) (d:Int) (hd:d<0 ∨ (n:Int)≤d) :
    word s n d=word s n (-1) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have h : i<n := by simpa using h₁
    simp only [read,bit]
    have h₃ : (i:Int)≠d := by omega
    have h₄ : (i:Int)≠ -1 := by omega
    simp [h₃,h₄]

theorem norm_start (s n:Nat) (d:Int) : ulam (word s n d)=ulam (word 0 n d) := by
  by_cases hs : s%2=0
  · congr 1
    apply List.ext_getElem
    · simp
    · intro i _ _
      have h : (s+i)%2=(0+i)%2 := by omega
      simp only [read,bit,h]
  · rw [← ulam_compl (word 0 n d)]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [read,compl,List.getElem_map,bit]
      have h : (s+i)%2=1 ↔ (0+i)%2≠1 := by omega
      by_cases hi : (0+i)%2=1 <;> by_cases he : (i:Int)=d <;> simp [h,hi,he]

def fuel : Nat → Word → Bool
  | 0,_ => false
  | r+1,w =>
      if w.length=1 then true else
        (List.range (w.length-1)).countP (fun k =>
          if k+1<w.length then
            let j:=w.length-(k+1)
            decide (w.take j ≠ w.drop j) && fuel r (w.take j) && fuel r (w.drop j)
          else false) == 1

theorem fuel_ok (r : Nat) (w : Word) (hw : w.length ≤ r) : fuel r w = ulam w := by
  induction r generalizing w with
  | zero =>
    have h : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w; rw [ulam_rule];rfl
  | succ r ih =>
    rw [fuel,ulam_rule]
    by_cases he : w.length=1
    · simp [he]
    simp only [if_neg he,evalCut]
    congr 2
    funext k
    by_cases hk : k+1<w.length
    · simp only [if_pos hk]
      rw [ih _ (by simp;omega), ih _ (by simp;omega)]
    · simp [hk]

theorem plain (s n:Nat) : ulam (word s n (-1)) = decide (n=1 ∨ n=2) := by
  rw [norm_start]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<5
    · have casesN : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
      rcases casesN with h|h|h|h|h <;> subst n <;> rw [← fuel_ok 4 _ (by simp)] <;> decide +kernel
    · rw [decide_eq_false_iff_not.mpr (by omega)]
      cases h : ulam (word 0 n (-1)) with
      | false => rfl
      | true =>
        obtain ⟨j,hj,hh,_,ha,hb⟩ := ulam_split (w:=word 0 n (-1)) (by simp;omega) h
        simp only [len] at hh
        rw [take_word _ _ _ _ (by omega), ih j hh] at ha
        rw [drop_word, outside_word  _ _ _ (Or.inl (by omega)),norm_start,ih (n-j) (by omega)] at hb
        have := of_decide_eq_true ha
        have := of_decide_eq_true hb
        omega

def literal (r:Nat) (i:Int) : Bool :=
  if 0≤i ∧ i<(r+1:Nat) then ulam (word 0 (r+1) i) else false

theorem as_literal (s n:Nat) (d:Int) (hn:0<n) (hd:0≤d ∧ d<(n:Int)) :
    ulam (word s n d) = literal (n-1) d := by
  have h : n-1+1=n := by omega
  simp [literal,h,hd,norm_start s n d]

/-- For a defect inside the word, the side not containing it must be an alternating factor of length one or two. -/
theorem cut_side (n l:Nat) (d:Int) (hn:5≤n) (hl:0<l ∧ l<n)
    (hd:0≤d ∧ d<(n:Int)) :
    evalCut (word 0 n d) l =
      if d<((n-l:Nat):Int) then (decide (l≤2) && literal (n-l-1) d)
      else (decide (n-l≤2) && literal (l-1) (d-((n-l:Nat):Int))) := by
  let j:=n-l
  have hj : 0<j ∧ j<n := by dsimp [j];omega
  have nl : n-j=l := by dsimp [j];omega
  simp only [evalCut,len,if_pos hl.2,take_word 0 n (n-l) d (Nat.sub_le n l),drop_word]
  change (decide (word 0 j d ≠ word (0+j) (n-j) (d-j)) && ulam (word 0 j d) &&
    ulam (word (0+j) (n-j) (d-j))) = _
  rw [nl]
  by_cases h : d<(j:Int)
  · rw [if_pos h, outside_word (0+j) l (d-j) (Or.inl (by omega)),plain,as_literal 0 j d hj.1 ⟨hd.1,h⟩]
    by_cases hshort : l≤2
    · have ne : word 0 j d ≠ word (0+j) l (-1) := by
        intro eq;have := congrArg List.length eq;simp only [len] at this;dsimp [j] at this;omega
      have h12 : l=1 ∨ l=2 := by omega
      rw [decide_eq_true ne, decide_eq_true h12]
      simp only [show n-l=j by rfl,decide_eq_true hshort,Bool.true_and,Bool.and_true]
    · have h12 : ¬(l=1 ∨ l=2) := by omega
      simp [hshort,h12]
  · rw [if_neg h, outside_word 0 j d (Or.inr (by omega)),plain,
        as_literal (0+j) l (d-j) hl.1 (by dsimp [j] at *;omega)]
    by_cases hshort : j≤2
    · have ne : word 0 j (-1) ≠ word (0+j) l (d-j) := by
        intro eq;have := congrArg List.length eq;simp only [len] at this;dsimp [j] at this;omega
      have h12 : j=1 ∨ j=2 := by omega
      rw [decide_eq_true ne, decide_eq_true h12]
      simp only [show n-l=j by rfl,decide_eq_true hshort,Bool.true_and,Bool.and_true]
    · have h12 : ¬(j=1 ∨ j=2) := by omega
      change _ = (decide (j≤2) && _)
      simp [hshort,h12]

end AltDefect
