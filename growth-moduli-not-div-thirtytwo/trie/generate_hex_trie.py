"""Generate untrusted data; Lean checks each local transition and tail index."""
from functools import cache
from pathlib import Path

chosen=list(map(int,Path('chosen48.txt').read_text().split()))
rows=[dict(zip(chosen,line.split())) for line in Path('witnesses48.txt').read_text().splitlines()]
@cache
def ul(w):
    return len(w)==1 or sum(ul(w[:i]) and ul(w[i:]) and w[:i]!=w[i:] for i in range(1,len(w)))==1
def step(st,b):
    x,fl=st
    y=x+b
    assert not any(ul(y[-n:]) for n in range(13,25)), (st,b)
    f=sum(fl[12-n]=='1' and ul(y[-n:]) for n in range(1,13))==1
    return y[1:],fl[1:]+str(int(f))
seed=22327536009
states=[(f'{seed//4096:023b}', f'{seed%4096:012b}')]
ids={'':0}
nodes=[('',0,'0')]
for row in rows:
    for tip in row.values():
        for j in range(1,len(tip)+1):
            p=tip[:j]
            if p in ids: continue
            parent=ids[p[:-1]]
            ids[p]=len(nodes)
            nodes.append((p,parent,p[-1]))
            states.append(step(states[parent],p[-1]))
for r in rows:
    for p in r.values():
        assert states[ids[p]][1][-1]=='1'

n=len(nodes)
data=['import PreparedTrie\nimport HexTailTable\nimport OddHexCore\nnamespace UlamGrowth.HexTrie\nopen TerminalTrie UlamGrowthAssembly\n']
data+=['def nodeArray : Array Node := #[\n']
for (p,parent,b),(x,f) in zip(nodes,states):
    code=int(x+f,2)
    data+=[f'  ⟨HexTail.bits "{p}",decode {code},{parent},{str(b=="1").lower()}⟩,\n']
data+= [']\n', 'def get (i : Nat) : Node := nodeArray[i]!\n']
data+= ['def indices : Array (Array Nat) := #['+
         ','.join('#['+','.join(str(ids[r[x]]) if x in r else '0' for x in range(48))+']' for r in rows)+']\n']
data+= [f'def bound : Nat := {n}\nend UlamGrowth.HexTrie\n']
Path('HexTrieData.lean').write_text(''.join(data))
batch=12
C=[]
for j,start in enumerate(range(1,n,batch)):
    count=min(batch,n-start)
    name=f'HexTrieBlock{j}'
    C.append(name)
    Path(name+'.lean').write_text(f'''import HexTrieData
namespace UlamGrowth.HexTrie
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem checked{j} : ((List.range' {start} {count}).all (fun i =>
    decide (TerminalTrie.localCheck HexTail.fast 13 get i))) = true := by decide +kernel
end UlamGrowth.HexTrie
''')
T=''.join('import '+x+'\n' for x in C)+'''namespace UlamGrowth.HexTrie
open TerminalTrie
'''
T+=f'theorem each (i : Nat) (hpos : 0<i) (hbound : i<bound) : localCheck HexTail.fast 13 get i := by\n  change i<{n} at hbound\n'
for j,start in enumerate(range(1,n,batch)):
    count=min(batch,n-start)
    if j+1<len(C): T+=f'  by_cases h{j} : i < {start+count}\n  · '
    else: T+='  '
    T+=f'exact of_decide_eq_true (List.all_eq_true.mp checked{j} i (List.mem_range\'_1.mpr (by omega)))\n'
T+='''theorem node_root : (get 0).path=[] ∧ (get 0).target=Odd.s0 := by decide +kernel

theorem state_at (i : Nat) (hi : i<bound) :
    followWith HexTail.fast 13 Odd.s0 (get i).path=some (get i).target :=
  TerminalTrie.sound HexTail.fast 13 bound Odd.s0 get node_root each i hi

#print axioms state_at
end UlamGrowth.HexTrie
'''
Path('HexTrieProof.lean').write_text(T)
for d in range(4):
    out='''import HexTrieSelect
namespace UlamGrowth.OddHex
'''
    for r in chosen:
        out+=f'theorem leaf{d}_{r} : LeafOK {d} {r} := by decide +kernel\n'
    out+=f'theorem validatedLeaves{d} (r : Fin 48) (hr : covered r.val=true) : LeafOK {d} r.val := by\n'
    out+='  have hc : r.val ∈ selected := by simpa [covered] using hr\n'
    out+='  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at hc\n'
    out+='  rcases hc with '+'|'.join(f'h{i}' for i in range(len(chosen)))+' <;> simp only [*]\n'
    for r in chosen:out+=f'  · exact leaf{d}_{r}\n'
    out+='end UlamGrowth.OddHex\n'
    Path(f'HexTrieLeaves{d}.lean').write_text(out)
print(n,len(C),len(chosen)*4)
