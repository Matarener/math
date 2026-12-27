"""Check product property in Section 9 on small read-once DAGs."""
from random import Random
from itertools import product
from math import log2
from collections import Counter,defaultdict
from functools import lru_cache
rng=Random(81030)
def H(a):
    return sum(v*log2(len(a)/v) for v in Counter(a).values())/len(a)
def case(n):
    # At each vertex u an address subset allowed for future queries
    # is determined by the bits of u which are still zero.
    last=(1<<n)-1
    arcs=defaultdict(list)
    for u in range(last):
        possible=[i for i in range(n) if not (u>>i&1)]
        for j in rng.sample(possible,min(len(possible),rng.randrange(1,4))):
            arcs[u].append((u|(1<<j),j,rng.randrange(2)))
    @lru_cache(None)
    def path(u,x):
        if u==last:return (u,)
        for v,i,b in arcs[u]:
            if x>>i&1==b:
                ans=path(v,x)
                if ans:return (u,)+ans
        return ()
    paths={x:path(0,x)[::2] for x in range(last+1) if path(0,x)}
    r=n//2
    M=defaultdict(set)
    for x,seq in paths.items():
        for a,b in zip(seq,seq[1:]):
            assert (a|b)==b and (a^b).bit_count()==2
            M[a,b].add(x&(a^b))
    tests=0
    for seq in set(paths.values()):
        for parts in product(*(M[u,v] for u,v in zip(seq,seq[1:]))):
            assert sum(parts) in paths
            tests+=1
    F=rng.sample(list(paths),rng.randint(1,len(paths)))
    K=max(Counter(x&t for x in F).most_common(1)[0][1] for t in range(last+1) if t.bit_count()==2)
    h=sum(H([paths[x][j:j+2] for x in F]) for j in range(r))
    assert r*(log2(len(F))-log2(K))<=h+log2(len(paths))+1e-8
    return tests
print("Nondeterministic graphs: 120. Spliced words checked:",sum(case(8) for _ in range(120)))
