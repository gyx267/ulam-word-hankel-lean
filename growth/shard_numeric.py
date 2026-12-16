from pathlib import Path
P=Path(__import__("sys").argv[1]).resolve(strict=True)
n=5359
chunk=64
prefix='''import FastNumeric
namespace UlamGrowth
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def chunkOK (i n : Nat) : Bool := (List.range n).all (fun j => numCheck (i+j))
theorem chunk_sound {i n k : Nat} (hc : chunkOK i n = true) (hi : i ≤ k) (hk : k < i+n) : numCheck k = true := by
  have hp := List.all_eq_true.mp hc (k-i) (List.mem_range.mpr (by omega))
  rwa [show i+(k-i)=k by omega] at hp
end UlamGrowth
'''
(P/'NumericChunkBase.lean').write_text(prefix)
groups=[]
for startBlock in range(0,(n+chunk-1)//chunk,2):
    i0=startBlock*chunk
    lim=min(n,(startBlock+2)*chunk)
    ks=list(range(i0,lim,chunk))
    idx=startBlock//2
    name='NumericChunk'+str(idx)
    groups.append((name,i0,lim))
    ts=['import NumericChunkBase','namespace UlamGrowth','set_option maxRecDepth 65536','set_option maxHeartbeats 0']
    for k in ks:
        ts.append(f'theorem chunk_{k} : chunkOK {k} {min(chunk,n-k)} = true := by decide +kernel')
    ts.append(f'theorem chunkBlock{idx} (k : Nat) (hlo : {i0} ≤ k) (hhi : k < {lim}) : numCheck k = true := by')
    for k in ks[:-1]:
        ts.append(f'  by_cases h{k} : k < {k+chunk}')
        ts.append(f'  · exact chunk_sound chunk_{k} (by omega) h{k}')
    ts.append(f'  exact chunk_sound chunk_{ks[-1]} (by omega) (by omega)')
    ts.append('end UlamGrowth')
    (P/(name+'.lean')).write_text('\n'.join(ts)+'\n')
ts=['import '+name for name,_,_ in groups]+['namespace UlamGrowth','theorem numericTableOk (k : Nat) (hk : k < truthSize) : numCheck k = true := by','  change k < 5359 at hk']
for idx,(name,i0,lim) in enumerate(groups[:-1]):
    ts.append(f'  by_cases h{idx} : k < {lim}')
    ts.append(f'  · exact chunkBlock{idx} k (by omega) h{idx}')
ts.append(f'  exact chunkBlock{len(groups)-1} k (by omega) (by omega)')
ts+=['#print axioms numericTableOk','end UlamGrowth']
(P/'NumericTable.lean').write_text('\n'.join(ts)+'\n')
print(len(groups))

