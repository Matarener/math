"""Finite tests for the Gap-MCSP paper, Python 3.10+, standard library only."""
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from random import Random
from math import log2, factorial
rng=Random(211223)
def H(vals):
    c=Counter(vals)
    return sum(k*log2(len(vals)/k) for k in c.values())/len(vals)

def programs():
    # 8 bits, 4 pairs. The order inside the next pair depends on state.
    ok=0
    for nondet in (False,True):
        for _ in range(200):
            W=rng.randrange(2,7)
            swap=[[rng.randrange(2) if not nondet else 0 for _ in range(W)] for j in range(4)]
            edges=[[[set(rng.randrange(W) for _ in range(1+int(nondet)*rng.randrange(2)))
                     for x in range(4)] for u in range(W)] for j in range(4)]
            paths={}
            for raw in product(range(4),repeat=4):
                prev={0:([0],[])}
                for i,v in enumerate(raw):
                    new={}
                    for u,(qs,xs) in prev.items():
                        x=2*(v&1)+(v>>1) if swap[i][u] else v
                        for dest in edges[i][u][x]:
                            new[dest]=qs+[dest],xs+[x]
                    prev=new
                if 0 in prev:paths[raw]=prev[0]
            if not paths: continue
            F=rng.sample(list(paths),rng.randrange(1,len(paths)+1))
            cap=log2(len(paths)); D=log2(len(F))
            total=state=0.0
            for j in range(4):
                pair=[(paths[f][0][j],paths[f][1][j]) for f in F]
                s=H([u for u,x in pair])
                total+=H(pair)-s
                state+=s
            assert total<=cap+1e-9
            K=max(max(Counter((paths[f][0][i],paths[f][1][i]) for f in F).values()) for i in range(4))
            assert state+1e-9>=4*(D-log2(K))-cap
            ok+=1
    print("Block entropy and lists, nonempty cases:",ok)

def nesting():
    for m in range(2,9):
        full=(1<<(1<<m))-1
        truth=[sum(((x>>j)&1)<<x for x in range(1<<m)) for j in range(m)]
        count=Counter()
        for p in permutations(range(m)):
            z=truth[p[-1]]
            for i in range(m-2,-1,-1):
                z=(z & truth[p[i]]) if i%2==0 else (z | truth[p[i]])
            count[z]+=1
        assert len(count)==factorial(m)//2 and set(count.values())=={2}
    print("Alternating formulas: arities 2 through 8, exactly two permutations per table")

def mul(a,b,d):
    P={2:7,3:11,4:19,5:37}[d]
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a>=1<<d:a^=P
    return z

def packed():
    # Finite analogues. Values of the polynomial signs use the low bit.
    tested=0
    for d in (2,3,4,5):
        L=1<<d
        for i,j in combinations(range(L),2):
            assert len({(a^mul(i,b,d),a^mul(j,b,d)) for a in range(L) for b in range(L)})==L*L
        for mask in range(1,1<<min(6,L)):
            signs=zeros=0
            for v in range(L):
                z=0;y=1
                for i in range(mask.bit_length()):
                    if mask>>i&1:z^=y
                    y=mul(y,v,d)
                zeros+=not z
                signs+=sum((-1)**(mul(z,u,d)&1) for u in range(L))
            assert signs==zeros*L and zeros<=mask.bit_length()-1
            tested+=1
    print("Pairwise uniform addresses and polynomial signs:",tested,"nonempty masks")

def control():
    # d=h=2 and two 4-bit tables. Prefix stores all eight bits.
    def read(T,x):
        if x<8:return (T>>x)&1
        a,b,u,v=(x>>(2*j)&3 for j in range(4))
        return (((T>>a)&1)&(u&1))^(((T>>(4+(a^b)))&1)&(mul(u,v,2)&1))
    def accepts(y):
        state=y&255
        return all(read(state,x)==(y>>x&1) for x in range(8,256))
    for T in range(256):
        y=sum(read(T,x)<<x for x in range(256))
        assert accepts(y)
        for j in [8,17,70,92,255]:assert not accepts(y^(1<<j))
    assert not accepts((1<<256)-256)
    print("Systematic control: 256 words, 1280 corruptions, one simple excluded word")

def circuits():
    # Full truth tables of small random acyclic circuits, arbitrary sites.
    n=8; full=(1<<(1<<n))-1; count=0
    for _ in range(350):
        vals=[sum(((x>>j)&1)<<x for x in range(1<<n)) for j in range(n)]
        loc=list(range(n));wires=[]
        for _ in range(rng.randrange(2,15)):
            a,b=rng.sample(range(len(vals)),2)
            t=rng.randrange(n)
            wires.extend([(loc[a],t),(loc[b],t)])
            loc.append(t)
            x,y=vals[a],vals[b]
            vals.append(rng.choice([x&y,x|y,x^y,x&(~y),full^(x|y)]))
        family=[i for i in range(1<<n) if vals[-1]>>i&1]
        if not family: continue
        U=log2(len(family))
        F=rng.sample(family,rng.randrange(1,len(family)+1))
        D=log2(len(F))
        for r in (2,4,8):
            length=n//r
            K=max(max(Counter((x&mask) for x in F).values())
                  for mask in range(1<<n) if mask.bit_count()==length)
            counts=[]
            for shift in range(length):
                def part(a):return ((a-shift)%n)//length
                cut=sum(part(a)!=part(b) for a,b in wires)
                counts.append(cut)
                assert 2*cut+1e-9>=r*(D-log2(K))-U
                count+=1
            assert sum(counts)<=sum(abs(a-b) for a,b in wires)
    print("Circuit partitions and shifts:",count)
if __name__=='__main__':
    programs();nesting();packed();control();circuits()
    print("All finite checks passed. No asymptotic claim follows from testing alone.")
