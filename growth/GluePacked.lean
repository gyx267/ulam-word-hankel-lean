import PadWitnessPacked
import WeightedWalkPath
import UlamPadding
import UlamWeightedSCCFast
namespace UlamGrowthAssembly
open UlamGrowth WeightedWalk UlamWeightedSCC

def root : Nat := 0
def adj (i : Nat) : List (Bool × Nat) := if i < size then (row i).edges else []
def wt (i : Nat) : Nat := if i < size then (row i).weight else 0
theorem okAt (i : Nat) (hi : i < size) : ok i = true :=
  List.all_eq_true.mp table_ok _ (List.mem_range.mpr hi)
theorem okParts (i : Nat) (hi : i < size) :
    ((((row i).edges.all fun e => decide (e.2 < size)) = true ∧
    (row i).weight ≤ 100000000) ∧ (row i).dist ≤ 40) ∧
    1142 * (row i).weight ≤ 1000 *
      ((row i).edges.map fun e => (row e.2).weight).foldl (· + ·) 0
    := by
  have h := okAt i hi
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

 theorem returnFlag (i : Nat) (hi : i < size) :
    (if (row i).dist = 0 then decide (i = 0)
     else (row i).edges.any fun e => decide ((row e.2).dist < (row i).dist)) = true := by
  have h := okAt i hi
  simp only [ok, Bool.and_eq_true] at h
  exact h.2
-- The specific arithmetic certificate is discharged in UlamWeightedSCCFast.
theorem adjBound {i j : Nat} {b : Bool} (he : (b,j) ∈ adj i) : i < size ∧ j < size := by
  have hi : i < size := by
    by_cases hh : i < size
    · exact hh
    · simp [adj,hh] at he
  have hh := (okParts i hi).1.1.1
  have hm : (b,j) ∈ (row i).edges := by simpa [adj,hi] using he
  exact ⟨hi, of_decide_eq_true (List.all_eq_true.mp hh _ hm)⟩
theorem wtBound (i : Nat) : wt i ≤ 100000000 := by
  by_cases hi : i < size
  · simpa [wt, hi] using (okParts i hi).1.1.2
  · simp [wt,hi]
theorem massEq (i : Nat) : mass (fun e : Bool × Nat => wt e.2) (adj i) =
    ((adj i).map (fun e => (row e.2).weight)).foldl (· + ·) 0 := by
  have aux (xs : List (Bool × Nat)) (hx : ∀ e ∈ xs, e.2 < size) (a : Nat) :
      ((xs.map fun e => (row e.2).weight).foldl (· + ·) a) =
      a + mass (fun e : Bool × Nat => wt e.2) xs := by
    induction xs generalizing a with
    | nil => simp [mass]
    | cons e es ih =>
      simp only [List.map_cons,List.foldl_cons,mass]
      rw [ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)), Nat.add_assoc]
      simp [wt,hx e List.mem_cons_self]
  simpa using (aux (adj i) (fun ⟨b,j⟩ h => (adjBound h).2) 0).symm
theorem wtStep (i : Nat) : 1142 * wt i ≤ 1000 * mass (fun e : Bool × Nat => wt e.2) (adj i) := by
  by_cases hi : i < size
  · rw [massEq]
    simpa [wt,adj,hi] using (okParts i hi).2
  · simp [wt,hi]
theorem reach_append {x y z : Nat} {u v : Word} (hu : Reach adj x u y) (hv : Reach adj y v z) :
    Reach adj x (u++v) z := by
  induction hu with
  | nil => exact hv
  | cons x y z b bs he hr ih => exact Reach.cons _ _ _ _ _ he (ih hv)
theorem returnWitness (i : Nat) (hi : i < size) :
    ∃ u : Word, u.length ≤ (row i).dist ∧ Reach adj i u root := by
  suffices H : ∀ d i, (row i).dist = d → i < size →
      ∃ u : Word, u.length ≤ d ∧ Reach adj i u root by exact H _ _ rfl hi
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hi
    have hh := returnFlag i hi
    by_cases h0 : (row i).dist = 0
    · simp [h0] at hh
      subst i
      exact ⟨[], Nat.zero_le _, Reach.nil root⟩
    · simp only [if_neg h0, List.any_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨bit,j⟩, hj, hjd⟩ := hh
      change (row j).dist < (row i).dist at hjd
      have he : (bit,j) ∈ adj i := by simpa [adj,hi] using hj
      obtain ⟨u,hu,hr⟩ := ih (row j).dist (by simpa [hd] using hjd) j rfl (adjBound he).2
      exact ⟨bit::u, by simp only [List.length_cons]; omega, Reach.cons _ _ _ _ _ he hr⟩
def EdgeSound : Prop :=
  ∀ i j : Nat, i < size → ∀ b, (b,j) ∈ (row i).edges →
    step 13 (decode (row i).bits) b = some (decode (row j).bits)
theorem follows (he : EdgeSound) {i j : Nat} {w : Word}
    (h : Reach adj i w j) :
    follow 13 (decode (row i).bits) w = some (decode (row j).bits) := by
  induction h with
  | nil => rfl
  | cons i y j b bs hm hr ih =>
    have hi := (adjBound hm).1
    have hm' : (b,y) ∈ (row i).edges := by simpa [adj,hi] using hm
    simp only [follow,he i y hi b hm',Option.some_bind,ih]
theorem reach_bound {i j : Nat} {w : Word} (h : Reach adj i w j) (hi : i < size) : j < size := by
  induction h with
  | nil => exact hi
  | cons x y z b bs he hr ih => exact ih (adjBound he).2
theorem accepted_extensions (hf : fast = ulam) (he : EdgeSound)
    (n : Nat) (hn : 143 ≤ n) (r : Word × Nat)
    (hr : r ∈ labeledWalks adj (n-143) root) :
    ∃ pad : Word, (base ++ (r.1 ++ pad)).length = n ∧
      ulam (base ++ (r.1 ++ pad)) = true := by
  have hroot : root < size := by decide
  obtain ⟨hlen,hreach⟩ := labeled_mem adj (n-143) root r hr
  have hs := reach_bound hreach hroot
  obtain ⟨u,hu,hret⟩ := returnWitness r.2 hs
  have hu40 : u.length ≤ 40 := Nat.le_trans hu (okParts r.2 hs).1.2
  obtain ⟨d,a,b,hd,hnEq⟩ := weightedPadding n u.length hn hu40
  obtain ⟨z,hpad,hacc⟩ := actualPadFastSound hf a b d hd
  have hseed : state 13 base = decode (row root).bits := by
    rw [seed_real hf]
    rfl
  have hreturn := follows he (reach_append hreach hret)
  have hrun : follow 13 (state 13 base) ((r.1 ++ u) ++ actualPad a b d) = some z := by
    rw [follow_append,hseed,hreturn,← hseed]
    exact hpad
  have hs13 : Safe 13 base := safe_cutoff_mono (by decide : 11 ≤ 13) (old_safe hf)
  obtain ⟨_,hstate⟩ := follow_sound (by decide : 3 ≤ 13) (by decide : 2*13-2 ≤ base.length) hs13 hrun
  have hb : base.length = 33 := by decide
  have hw : (base ++ (r.1 ++ (u ++ actualPad a b d))).length = n := by
    simp only [List.length_append,hb,hlen,actualPad_length a b d hd]
    omega
  refine ⟨u ++ actualPad a b d,hw,?_⟩
  rw [List.append_assoc] at hstate
  have hl : 2*13-2 ≤ (base ++ (r.1 ++ (u ++ actualPad a b d))).length := by omega
  rw [← state_accepts (by decide : 2 ≤ 13) hl, hstate]
  exact hacc
theorem assembled (hf : fast = ulam) (he : EdgeSound)
    (hlabels : ∀ i, (adj i).Pairwise (fun a b => a.1 ≠ b.1)) (t : Nat) :
    1142^t ≤ 1000^t * countUlam (t+149) := by
  classical
  let n := t + 149
  let rs := labeledWalks adj (n-143) root
  let pad (r : Word × Nat) : Word :=
    if hr : r ∈ rs then Classical.choose (accepted_extensions hf he n (by dsimp [n]; omega) r hr)
    else []
  let ws := rs.map (fun r => base ++ (r.1 ++ pad r))
  have hn : ws.Nodup := by
    have hh := labeled_padded_nodup adj hlabels pad (n-143) root
    change (rs.map (fun r => base ++ (r.1 ++ pad r))).Nodup
    have hmap : rs.map (fun r => base ++ (r.1 ++ pad r)) =
        (rs.map (fun r => r.1 ++ pad r)).map (fun w => base ++ w) := by simp [List.map_map]
    rw [hmap,List.Nodup,List.pairwise_map]
    apply hh.imp
    intro a b hne heq
    exact hne (List.append_cancel_left heq)
  have hg : ∀ w ∈ ws, w.length = n ∧ ulam w = true := by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    dsimp only [pad]
    rw [dif_pos hr]
    exact Classical.choose_spec (accepted_extensions hf he n (by dsimp [n]; omega) r hr)
  have hwc : rs.length ≤ countUlam n := by
    have h := candidate_count n ws hn hg
    simpa [ws] using h
  have hm := labeled_mass adj wt 1142 1000 100000000 wtStep wtBound (n-143) root
  have hwr : wt root = 49872505 := by decide
  rw [hwr] at hm
  have ht : n-143 = t+6 := by dsimp [n]; omega
  have hmul := Nat.mul_le_mul_left (1000^(n-143)*100000000) hwc
  have hu := Nat.le_trans hm hmul
  rw [ht] at hu
  exact UlamPadding.remove_weight _ _ hu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem labels_ok : ((List.range size).all fun i =>
    decide ((row i).edges.Pairwise (fun a b => a.1 ≠ b.1))) = true := by decide +kernel
theorem labels (i : Nat) : (adj i).Pairwise (fun a b => a.1 ≠ b.1) := by
  by_cases h : i < size
  · rw [adj,if_pos h]
    exact of_decide_eq_true (List.all_eq_true.mp labels_ok _ (List.mem_range.mpr h))
  · simp [adj,h]
theorem final_under_certificates (hf : fast = ulam) (he : EdgeSound) (t : Nat) :
    1142^t ≤ 1000^t * countUlam (t+149) := assembled hf he labels t
#print axioms labels_ok
#print axioms final_under_certificates
end UlamGrowthAssembly
