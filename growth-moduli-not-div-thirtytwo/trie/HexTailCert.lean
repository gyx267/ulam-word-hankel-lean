import HexTrieProof
import HexTrieLeaves0
import HexTrieLeaves1
import HexTrieLeaves2
import HexTrieLeaves3

namespace UlamGrowth.OddHex
open HexTail (tailBits48)

theorem tailFacts : TailFacts tailBits48 := by
  intro d r hr
  have hdisj : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  have h : LeafOK d.val r.val := by
    rcases hdisj with h|h|h|h <;> rw [h]
    · exact validatedLeaves0 r hr
    · exact validatedLeaves1 r hr
    · exact validatedLeaves2 r hr
    · exact validatedLeaves3 r hr
  obtain ⟨hi,hp,ha,hl,hd,hw,hv⟩ := h
  have hf := HexTrie.state_at _ hi
  rw [hp,HexTail.fast_eq,followWith_original] at hf
  refine ⟨?_,hl,hd,hw,hv⟩
  rw [hf]
  exact ha

#print axioms tailFacts
end UlamGrowth.OddHex
