import HexTrieData
namespace UlamGrowth.HexTrie
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem checked10 : ((List.range' 121 12).all (fun i =>
    decide (TerminalTrie.localCheck HexTail.fast 13 get i))) = true := by decide +kernel
end UlamGrowth.HexTrie
