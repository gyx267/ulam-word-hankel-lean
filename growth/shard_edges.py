from pathlib import Path
P=Path(__import__("sys").argv[1]).resolve(strict=True)
n=638
prefix='''import PadWitnessPacked
import UlamWeightedSCCFast
namespace UlamGrowth
open UlamWeightedSCC
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkEdgesAt (i : Nat) : Bool := (row i).edges.all (fun e =>
  decide (stepWith fast 13 (decode (row i).bits) e.1 = some (decode (row e.2).bits)))
def checkEdgeChunk (i n : Nat) : Bool := (List.range n).all (fun j => checkEdgesAt (i+j))
theorem edgeChunk_sound {i n k : Nat} (hc : checkEdgeChunk i n = true) (hi : i ≤ k) (hk : k < i+n) : checkEdgesAt k = true := by
  have hp := List.all_eq_true.mp hc (k-i) (List.mem_range.mpr (by omega))
  rwa [show i+(k-i)=k by omega] at hp
end UlamGrowth
'''
(P/'EdgeChunkBase.lean').write_text(prefix)
step=8
groups=[]
for i0 in range(0,n,64):
    lim=min(n,i0+64)
    ks=list(range(i0,lim,step))
    idx=len(groups)
    name='EdgeChunk'+str(idx)
    groups.append((name,i0,lim))
    ts=['import EdgeChunkBase','namespace UlamGrowth','set_option maxRecDepth 65536','set_option maxHeartbeats 0']
    for k in ks:
        ts.append(f'theorem edgeChunk_{k} : checkEdgeChunk {k} {min(step,n-k)} = true := by decide +kernel')
    ts.append(f'theorem edgeBlock{idx} (k : Nat) (hlo : {i0} ≤ k) (hhi : k < {lim}) : checkEdgesAt k = true := by')
    for k in ks[:-1]:
        ts.append(f'  by_cases h{k} : k < {k+step}')
        ts.append(f'  · exact edgeChunk_sound edgeChunk_{k} (by omega) h{k}')
    ts.append(f'  exact edgeChunk_sound edgeChunk_{ks[-1]} (by omega) (by omega)')
    ts.append('end UlamGrowth')
    (P/(name+'.lean')).write_text('\n'.join(ts)+'\n')
ts=['import '+name for name,_,_ in groups]+['namespace UlamGrowth','open UlamWeightedSCC','theorem finiteEdges (k : Nat) (hk : k < size) : checkEdgesAt k = true := by','  change k < 638 at hk']
for idx,(name,i0,lim) in enumerate(groups[:-1]):
    ts.append(f'  by_cases h{idx} : k < {lim}')
    ts.append(f'  · exact edgeBlock{idx} k (by omega) h{idx}')
ts.append(f'  exact edgeBlock{len(groups)-1} k (by omega) (by omega)')
ts.append('''theorem edge_sound (hf : fast = ulam) (i j : Nat) (hi : i < size) (b : Bool)
    (he : (b,j) ∈ (row i).edges) : step 13 (decode (row i).bits) b = some (decode (row j).bits) := by
  have h := List.all_eq_true.mp (finiteEdges i hi) (b,j) he
  have hh := of_decide_eq_true h
  rwa [hf] at hh

#print axioms edge_sound
end UlamGrowth
''')
(P/'EdgeTable.lean').write_text('\n'.join(ts)+'\n')
print(len(groups))
