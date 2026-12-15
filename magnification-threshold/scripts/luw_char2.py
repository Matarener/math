"""Independent check of the Lazebnik-Ustimenko-Woldar zero-invariant slice of D(k,q)
in characteristic two (q = 2^h, k = 4t-1).

Usage:
  python luw_char2.py 2 2 --slice   # q=4,k=7: invariants, full slice, regularity, exact girth
  python luw_char2.py 3 2           # q=8,k=7: invariants on random edges
  python luw_char2.py 2 3           # q=4,k=11: invariants on random edges
"""
# Independent check of the LUW zero-invariant slice of D(k,q) in characteristic 2.
# Coordinates (LUW order): x1, x11, x12, x21, x22, x'22, x23, x32, x33, x'33, x34, x43, ...
import random, sys
from collections import deque
h=int(sys.argv[1]) if len(sys.argv)>1 else 2
t=int(sys.argv[2]) if len(sys.argv)>2 else 2
q=1<<h; k=4*t-1
MOD={2:0b111,3:0b1011,4:0b10011}[h]
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a&q: a^=MOD
    return r
def names(k):
    out=[(1,)];i=1
    seq=[]
    # generate names in LUW order
    seq=['1','11','12','21']
    i=2
    while len(seq)<k:
        seq+= [f'{i}{i}',f"{i}{i}'",f'{i}{i+1}',f'{i+1}{i}']; i+=1
    return seq[:k]
NM=names(k)
def coords(vec): return dict(zip(NM,vec))
def line_from(p,l1):
    # LUW eq (2.1) with char 2 (minus = plus)
    P=coords(p); L={'1':l1}
    for nm in NM[1:]:
        if nm=='11': L[nm]=P['11']^mul(l1,P['1'])
        elif nm=='12': L[nm]=P['12']^mul(L['11'],P['1'])
        elif nm=='21': L[nm]=P['21']^mul(l1,P['11'])
        else:
            if nm.endswith("'"):
                i=int(nm[0]); L[nm]=P[nm]^mul(L[f'{i}{i-1}'],P['1'])
            else:
                a,b=int(nm[0]),int(nm[1])
                if a==b: L[nm]=P[nm]^mul(l1,P[f'{a-1}{a}'])
                elif b==a+1: L[nm]=P[nm]^mul(L[f'{a}{a}'],P['1'])
                else: L[nm]=P[nm]^mul(l1,P[f"{b}{b}'"])   # l_{i+1,i}-p_{i+1,i}=l1 p'_{ii}
    return tuple(L[nm] for nm in NM)
def point_from(l,p1):
    # solve same equations for p given l and p1
    L=coords(l); P={'1':p1}
    for nm in NM[1:]:
        if nm=='11': P[nm]=L['11']^mul(L['1'],p1)
        elif nm=='12': P[nm]=L['12']^mul(L['11'],p1)
        elif nm=='21': P[nm]=L['21']^mul(L['1'],P['11'])
        elif nm.endswith("'"):
            i=int(nm[0]); P[nm]=L[nm]^mul(L[f'{i}{i-1}'],p1)
        else:
            a,b=int(nm[0]),int(nm[1])
            if a==b: P[nm]=L[nm]^mul(L['1'],P[f'{a-1}{a}'])
            elif b==a+1: P[nm]=L[nm]^mul(L[f'{a}{a}'],p1)
            else: P[nm]=L[nm]^mul(L['1'],P[f"{b}{b}'"])
    return tuple(P[nm] for nm in NM)
def inv(vec,ispoint):
    X=coords(vec)
    def g(a,b,prime=False):
        if (a,b)==(0,0): return 1   # x00=-1=1, x'00=1 in char 2
        if (a,b)==(0,-1) : return 0
        if (a,b)==(0,1): return X['1'] if ispoint else 0
        if (a,b)==(1,0): return 0 if ispoint else X['1']
        if (a,b)==(1,1): return X['11']
        key=f'{a}{b}'+("'" if prime else '')
        return X.get(key,0)
    res=[]
    for r in range(2,t+1):
        s=0
        for i in range(r+1):
            s^=mul(g(i,i),g(r-i,r-i,prime=True)) ^ mul(g(i,i+1),g(r-i,r-i-1))
        res.append(s)
    return res
rnd=random.Random(1)
# 1) invariance along random edges of the full graph
bad=0
for _ in range(3000):
    p=tuple(rnd.randrange(q) for _ in range(k)); l=line_from(p,rnd.randrange(q))
    if inv(p,True)!=inv(l,False): bad+=1
    assert point_from(l,p[0])==p
print("q=%d k=%d: invariant mismatches on 3000 random edges: %d"%(q,k,bad))
if '--slice' not in sys.argv: sys.exit(0)
# 2) build zero slice (needs q^k enumeration), check size, regularity, girth
from itertools import product
pts=[p for p in product(range(q),repeat=k) if not any(inv(p,True))]
print("slice points:",len(pts),"expected",q**(k-t+1))
idx={p:i for i,p in enumerate(pts)}; lidx={}; adj=[[] for _ in pts]; ladj=[]
for p in pts:
    for l1 in range(q):
        l=line_from(p,l1)
        assert not any(inv(l,False))
        if l not in lidx: lidx[l]=len(lidx); ladj.append([])
        adj[idx[p]].append(lidx[l]); ladj[lidx[l]].append(idx[p])
print("lines:",len(lidx),"line degrees:",set(map(len,ladj)))
P=len(pts); nbr=[ [P+x for x in a] for a in adj]+[a[:] for a in ladj]
V=len(nbr); best=10**9
roots=range(V) if V<=20000 else rnd.sample(range(V),400)
for s in roots:
    dist=[-1]*V; par=[-1]*V; dist[s]=0; dq=deque([s])
    while dq:
        u=dq.popleft()
        if 2*dist[u]+1>=best: break
        for w in nbr[u]:
            if dist[w]<0: dist[w]=dist[u]+1; par[w]=u; dq.append(w)
            elif w!=par[u]: best=min(best,dist[u]+dist[w]+1)
print("girth over",len(roots),"roots:",best,"(LUW bound k+5 =",k+5,")")
