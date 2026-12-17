from functools import cache
from pathlib import Path
base='110110010110100110010110100110010'
a,b='110100110010','11010010110100110010110100110010'
ends=[['11000100', '1100101100011011', '11010010', '1101', '110001010110', '110001101111'], ['11010', '1100011011011', '110010110', '1100101100111', '11010011100100100', '1'], ['1100010000', '110010110000011011', '11000101100010', '11000101100011', '1101001101001111100100', '1100101101'], ['11000100000', '11010011101111110010101', '11000101110', '1100101', '1100010000001101010', '11000110111']]
xs=[base[-23:]+s for s in [a,b]+sum(ends,[])]
words=sorted({w[i:j] for w in xs for i in range(len(w)) for j in range(i+1,min(len(w)+1,i+25))},key=lambda x:(len(x),x))
ids={w:i for i,w in enumerate(words)}
@cache
def ul(w):
 return len(w)==1 or sum(ul(w[:i]) and ul(w[i:]) and w[:i]!=w[i:] for i in range(1,len(w)))==1
bitstr=lambda w:'bits "'+w+'"'
data=[]
for i in range(0,len(words),32):
 S=[]
 for w in words[i:i+32]:
  S.append('⟨'+str(len(w))+','+str(int(w,2))+', '+str(ul(w)).lower()+', #['+','.join('('+str(ids[w[:-j]])+','+str(ids[w[-j:]])+')' for j in range(1,len(w)))+']⟩')
 data.append('def data'+str(i//32)+' : Array TruthRow := #[\n'+',\n'.join(S)+'\n]')
def branch(lo,hi,leaf,pivot,s):
 if lo+1==hi:return leaf(lo)
 m=(lo+hi)//2
 return f'(if {s} < {pivot(m)} then {branch(lo,m,leaf,pivot,s)} else {branch(m,hi,leaf,pivot,s)})'
S='''import Growth
open UlamGrowth
namespace UlamGrowth.BalancedSix
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def bits (s : String) : Word := s.toList.map (· == '1')
def A : Word := blockA
def B : Word := blockB
'''
S+='def ends : Array (Array Word) := #['+','.join('#['+','.join(map(bitstr,L))+']' for L in ends)+']\n'
S+='def tailBits (d r : Nat) : Word := ends[d]![r]!\n'
S+='\n'.join(data)+'\n'
S+='def getData (b : Nat) : Array TruthRow := '+branch(0,len(data),lambda i:'data'+str(i),lambda i:i,'b')+'\n'
S+='def tab (i : Nat) : TruthRow := (getData (i/32))[i%32]!\n'
S+='def key (w : Word) : Nat := w.foldl (fun a b => a*2 + if b then 1 else 0) 1\n'
S+="""def findAddr (target lo width : Nat) : Nat → Nat
  | 0 => lo
  | fuel+1 =>
    if width ≤ 1 then lo
    else
      let mid := lo + width/2
      let r := tab mid
      if target < 2^r.len+r.bits then findAddr target lo (width/2) fuel
      else findAddr target mid (width-width/2) fuel
"""
S+=f'def addr (w : Word) : Nat := findAddr (key w) 0 {len(words)} 20\n'
S+=f'def fast : Word → Bool := lookupTruth tab {len(words)} addr\n'
Path('BalancedSixTableData.lean').write_text(S+'end UlamGrowth.BalancedSix\n')
chunks=(len(words)+31)//32
files=[]
for batch in range((chunks+3)//4):
    name=f'BalancedSixChunk{batch}'
    files.append(name)
    T='import BalancedSixTableData\nopen UlamGrowth\nnamespace UlamGrowth.BalancedSix\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n'
    for j in range(batch*4,min(chunks,batch*4+4)):
        a,n=j*32,min(32,len(words)-j*32)
        T+=f"theorem chunk{j} : ((List.range' {a} {n}).all (checkTruth tab)) = true := by decide +kernel\n"
    Path(name+'.lean').write_text(T+'end UlamGrowth.BalancedSix\n')
T=''.join('import '+n+'\n' for n in files)+'open UlamGrowth\nnamespace UlamGrowth.BalancedSix\n'
T+=f'theorem tableChecked (i : Nat) (hi : i < {len(words)}) : checkTruth tab i = true := by\n'
for j in range(chunks):
    a,n=j*32,min(32,len(words)-j*32)
    if j+1 < chunks:
        T+=f"  by_cases h{j} : i < {a+n}\n  · exact List.all_eq_true.mp chunk{j} i (List.mem_range'_1.mpr (by omega))\n"
    else: T+=f"  exact List.all_eq_true.mp chunk{j} i (List.mem_range'_1.mpr (by omega))\n"
T+=f'theorem fast_eq : fast = ulam := lookupTruth_eq tab {len(words)} tableChecked addr\nend UlamGrowth.BalancedSix\n'
Path('BalancedSixTable.lean').write_text(T)
print(len(words))
