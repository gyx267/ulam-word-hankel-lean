import HexTrieData
namespace UlamGrowth.OddHex

open Odd (rawValue)
open HexTail (tailBits48)

def LeafOK (d r : Nat) : Prop :=
  let i := HexTrie.indices[d]![r]!
  let w := tailBits48 d r
  i<HexTrie.bound ∧ (HexTrie.get i).path=w ∧ (HexTrie.get i).target.flags[11]! = true ∧
    w.length≤51 ∧ w.length%4=d ∧ 4≤w.length ∧ rawValue 2 w%48=r

instance (d r : Nat) : Decidable (LeafOK d r) := by unfold LeafOK; infer_instance
end UlamGrowth.OddHex
