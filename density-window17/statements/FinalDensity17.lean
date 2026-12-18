import FinalArcs16
import TreeFull
import FinalLevels
open UlamWindowLean UlamPackedCap Arcs16 NumCap CapFinal UlamWindowCap
theorem uniform_seventeen (m:Nat) (hm:16<m) : layers 16 m ≤ 2^m*556916 := by
  have cap := window_cap (A:=A) (P:=P) 16 enc c (P 0) allBit arc (fun x _=>lev x) CapTree.step1
  have v := literal_capacity_bound m 16 c hm cap
  simpa only [total] using v
#print axioms uniform_seventeen
