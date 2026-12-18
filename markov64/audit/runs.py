"""Independent full 64-bit count, by ordered run parities (not bit DP)."""
from collections import Counter
from math import comb
from fractions import Fraction
from functools import lru_cache
@lru_cache(None)
def fill(n,r,q):
    if r==0: return int(n==0 and q==0)
    spare=n-(2*r-q)
    return 0 if spare<0 or spare%2 else comb(spare//2+r-1,r-1)
def cycles(n):
    dist={}
    for end in (0,1):
        cats=Counter({(0,0,0):1})
        counts=[0,0]
        for run in range(1,n+1):
            color=(end+run-1)%2
            counts[color]+=1
            new=cats.copy() # prepend an even run; no contribution
            for (q0,q1,x),v in cats.items():
                sign=1 if (q0+q1)%2==0 else -1
                new[q0+(color==0),q1+(color==1),(x+color*sign)%3]+=v
            cats=new
            for h in range(counts[1], n-counts[0]+1):
                z=[0,0,0]
                for (q0,q1,x),v in cats.items():
                    z[x]+=v*fill(n-h,counts[0],q0)*fill(h,counts[1],q1)
                if sum(z): dist[color,end,h,run-1]=z
    return dist
def brute(n):
    d={}
    for i in range(2**n):
        w=tuple(map(int,bin(i)[2:].zfill(n)))
        key=w[0],w[-1],sum(w),sum(a!=b for a,b in zip(w,w[1:]))
        d.setdefault(key,[0,0,0])[i%3]+=1
    return d
if __name__=='__main__':
    for n in range(1,13): assert brute(n)==cycles(n)
    print('All type and residue counts matched explicit words for n=1..12')
    n=64; d=cycles(n)
    def audit(dx):
        f=0; ft=0; wins=[]; best=Fraction(-1,1); total=0
        for key,v in dx.items():
            a,b,c=v; s=a+b+c; total+=s
            if sum(z>0 for z in v)==1: f+=s;ft+=1;continue
            q=Fraction(a*a+b*b+c*c-a*b-b*c-c*a,s*s)
            if q>best: best=q; wins=[]
            if q==best: wins.append((key,(a,b,c)))
        print('words',total,'types',len(dx),'frozen mass',f,'frozen types',ft,'max',best,'winners',sorted(wins))
        return total,len(dx),f,best
    assert audit(d)==(2**n,4034,2052,Fraction(7,16))
    assert audit({k:v for k,v in d.items() if k[0]==0})==(2**63,2017,1026,Fraction(7,16))
