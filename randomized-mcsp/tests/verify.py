"""Independent small tests. Python 3.10+; no project imports. Run without -O."""
from collections import Counter
from itertools import combinations, product
from random import Random
rng=Random(34811)
stats=Counter()
def basis(rows):
    piv={}
    keep=[]
    for w in rows:
        z=w
        while z:
            i=z.bit_length()
            if i not in piv:
                piv[i]=z
                keep.append(w)
                break
            z^=piv[i]
    return keep

def audit(n,ops,B):
    # ops: (kind, parent tuple, input negation mask or arbitrary oracle LUT)
    N=1<<n
    allbits=(1<<N)-1
    tt=[sum(((x>>i)&1)<<x for x in range(N)) for i in range(n)]
    lin=[1<<i for i in range(n)]
    out=n+len(ops)-1
    use=Counter([out])
    taps=[]
    gates={}
    oracle=set()
    a=0
    loss=0
    for i,(kind,ins,sign) in enumerate(ops,n):
        use.update(ins)
        if kind=='Q':
            oracle.add(i)
            taps.extend(ins)
            tt.append(sum(((sign>>sum(((tt[u]>>x)&1)<<j for j,u in enumerate(ins)))&1)<<x for x in range(N)))
            lin.append(0)
            continue
        gates[i]=(kind,ins,sign)
        l,r=ins
        u,v=tt[l]^(allbits if sign&1 else 0),tt[r]^(allbits if sign&2 else 0)
        if kind=='A':
            a+=1
            tt.append(u&v)
            # Ordered independent pairs losing one change
            loss+=2*(allbits^(u|v)).bit_count()*(u^v).bit_count()
            lin.append(0)
        else:
            tt.append(u^v)
            lin.append(lin[l]^lin[r])
    taps.append(out)
    checkrows=[lin[i] for i in taps]+[lin[j] for g,ins,_ in gates.values() if g=='A' for j in ins]
    for w in range(1,N):
        if not any((r&w).bit_count()%2 for r in checkrows):
            stats['periods']+=1
            assert all(not ((tt[out]>>x ^ tt[out]>>(x^w))&1) for x in range(N))
    if not all(use[i] for i in range(n,out+1)): return
    stats['circuits']+=1
    stats['with_oracles']+=bool(oracle)
    stats['adaptive']+=any(any(j in oracle for j in ops[i-n][1]) for i in oracle)
    S=len(gates)
    assert sum(use[i]-1 for i in range(out+1))==S-n+len(taps)-len(oracle)
    if oracle:
        # Independent oracle-pair test. Pack actual solutions with disjoint
        # changes on ALL physical signals at the two ends.
        sig=[sum(((f>>x)&1)<<i for i,f in enumerate(tt)) for x in range(N)]
        transcripts=sum(1<<i for i in set(taps[:-1])|oracle)
        def pack(candidates,limit):
            if limit<=0: return 0
            opts={0:0}
            for w in sorted(set(candidates),key=int.bit_count):
                for z,count in list(opts.items()):
                    if w&z: continue
                    if count+1>=limit: return limit
                    opts[z|w]=max(opts.get(z|w,0),count+1)
            return max(opts.values())
        for x,y in combinations(range(N),2):
            c=sig[x]^sig[y]
            if c>>out: continue
            bit=lambda i: (c>>i)&1
            t=sum(map(bit,taps[:-1]))
            e0=sum(map(bit,oracle))
            e=m=lost=0
            for g,(_,ins,_) in gates.items():
                d=sum(map(bit,ins))
                if d==2:
                    m+=bit(g)
                    e+=1-bit(g)
                if d==1: lost+=1-bit(g)
            D=(x^y).bit_count()
            Dw=sum((use[i]-1)*bit(i) for i in range(out+1))
            assert Dw==m+2*e-D-e0+lost+t
            stats['pair_identity']+=1
            need=2*D-2*(e+t)-m
            if need<=0: continue
            opts=[w for z in sig if not ((w:=z^sig[x])&~c)
                  and (w&transcripts) in (0,c&transcripts)]
            assert 0 in opts and c in opts
            got=pack([w for w in opts if w],need)
            got+=pack([w^c for w in opts if w!=c],need-got)
            assert got>=need
            stats['pair_packing']+=1
            stats['changed_transcript']+=int(t!=0)
    # Affine forms stored as low n bits of mask and bit n of sign.
    def at(f,x): return ((f&(x|N)).bit_count()&1)
    labels={}
    U=0
    for i in range(n,out+1):
        if use[i]>1:
            err,labels[i]=min(((tt[i]^tt[j]^(c*allbits)).bit_count(),(1<<j)|c*N)
                              for j in range(n) for c in (0,1))
            U+=err*(use[i]-1)
    # A node is (kind, affine form or None, children, sign, physical id, size).
    trees=[]
    cuts=set()
    J=0
    def leaf(k,f,i): return k,f,(),0,i,0
    def part(i,root=False):
        nonlocal J
        if i<n: return leaf('v',1<<i,i)
        if not root and i in labels: return leaf('l',labels[i],i)
        if i in oracle: return leaf('c',None,i)
        op,ins,sign=gates[i]
        left,right=(part(u) for u in ins)
        size=1+left[5]+right[5]
        assert size<2*B
        f=None
        if left[1]!=None and right[1]!=None:
            x,y=left[1]^((sign&1)*N),right[1]^(((sign>>1)&1)*N)
            if op=='X': f=x^y
            elif x==0 or y==0 or x^y==N: f=0
            elif x==N: f=y
            elif y==N or x==y: f=x
            else: J+=1
        node=op,f,(left,right),sign,i,size
        if not root and size>=B:
            cuts.add(i)
            trees.append((node,None))
            return leaf('c',None,i)
        return node
    for i in labels:
        if i in gates: trees.append((part(i,True),i))
    for i in taps: trees.append((part(i),None))
    H=len(cuts)
    assert sum(t[5] for t,_ in trees)==S and H*B<=S
    assert J*N*N<=4*loss+16*U*N
    stats['cuts']+=H
    stats['initial_and']+=J
    totalq=0
    extra=Counter()
    masks=[allbits]
    for i in range(1,N):
        k=i&-i
        masks.append(masks[i^k]^tt[k.bit_length()-1] if i!=k else allbits^tt[k.bit_length()-1])
    # masks[i] has ones precisely where parity i is zero.
    for x in range(N):
        stats['anchors']+=1
        wrong={i for i in labels if at(labels[i],x)!=((tt[i]>>x)&1)}
        ux=sum(use[i]-1 for i in wrong)
        rows=[labels[i]&(N-1) for i in oracle if i in labels and i not in wrong]
        free=0
        marks=0
        chains=0
        # An affine subtree untouched by repairs is a single side form.
        def prune(t):
            nonlocal marks
            k,f,kids,sg,i,_=t
            if not kids:
                if k=='c' or (k=='l' and i in wrong):
                    marks+=1
                    return None
                return f
            l,r=map(prune,kids)
            if isinstance(l,int) and isinstance(r,int):
                if f is not None: return f
                rows.extend([l&(N-1),r&(N-1)])
                marks+=1
                return None
            if isinstance(l,int) or isinstance(r,int):
                side,child=(l,r) if isinstance(l,int) else (r,l)
                inv=sg&1 if isinstance(l,int) else (sg>>1)&1
                return [(k,side^inv*N,i)]+(child or [])
            pay(l)
            pay(r)
            return None
        def pay(chain):
            nonlocal chains
            if not chain: return
            chains+=1
            parity=0
            local=[]
            for kind,f,i in chain:
                w=f&(N-1)
                if kind=='X': parity^=w
                else:
                    if len(basis(local+[w]))>len(local):
                        local.append(w)
                        if len(local)>4: extra[i]+=1
                    if not at(f,x): break
            rows.extend(local+[parity])
        for t,goal in trees:
            z=prune(t)
            goalform=labels[goal] if goal!=None and goal not in wrong else N*((tt[t[4]]>>x)&1)
            if isinstance(z,int):
                assert at(z^goalform,x)==0
                rows.append((z^goalform)&(N-1))
                free+=int(goal!=None and goal not in wrong and z==goalform)
            else:
                pay(z)
                rows.append(goalform&(N-1))
        assert chains<=2*marks and marks<=H+J+2*ux+len(oracle)
        kept=basis(rows)
        q=len(kept)
        totalq+=q
        I=sum(w.bit_count() for w in kept)
        assert sum(max(0,w.bit_count()-2) for w in kept)<=S-a
        if not oracle:
            assert I<=S+1-len(labels)+3*(len(labels)-free)
            assert (len(labels)-free-3*ux-H-J)*N<=6*U
        assert I<=S-a+2*q
        # Test the whole affine fibre against the actual circuit and its oracle queries.
        fibre=allbits
        for r in kept:
            fibre&=masks[r] if not at(r,x) else allbits^masks[r]
        for i in taps:
            assert not (fibre & (tt[i]^(allbits*((tt[i]>>x)&1))))
        # With short moves of radius 2, dimension is the number of zero
        # or repeated columns. All words reached have identical output.
        cols={tuple((w>>j)&1 for w in kept) for j in range(n)}
        d=n-sum(any(c) for c in cols)
        assert I>=2*(n-d)-q
        assert 1<<d <= fibre.bit_count()
    for i,v in extra.items(): assert v*16<=N
    stats['tails']+=sum(extra.values())
    assert 16*totalq<=16*((1+H+len(taps)-1+len(oracle))*N+9*U+13*((H+J+len(oracle))*N+2*U))+a*N


def run():
    # All ordered topological 3-gate sequences with two distinct parents
    # selected in increasing order, all inputs and gates used, 5 gate types.
    choices=[('X',0)]+[('A',i) for i in range(4)]
    for dep in product(*(list(combinations(range(3+i),2)) for i in range(3))):
        if set(sum(dep,()))!=set(range(5)): continue
        for typ in product(choices,repeat=3):
            ops=[(g,e,s) for e,(g,s) in zip(dep,typ)]
            for b in (2,5): audit(3,ops,b)
    print('Exhaustive stage',dict(stats))
    for n in (4,5,6):
        for z in range(160):
            ops=[]
            pool=list(range(n))
            for _ in range(7):
                kind=rng.choice(['A','X','A','X','Q'])
                ins=tuple(rng.choices(range(n+len(ops)),k=3 if kind=='Q' else 2))
                for i in ins:
                    if i in pool: pool.remove(i)
                pool.append(n+len(ops))
                ops.append((kind,ins,rng.randrange(256 if kind=='Q' else 4)))
            while len(pool)>1:
                l,r=pool.pop(),pool.pop()
                pool.append(n+len(ops))
                ops.append((rng.choice('AX'),(l,r),rng.randrange(4)))
            audit(n,ops,rng.randrange(2,10))
    for signs in range(8):
        audit(8,[('A',(0,1),0)]+[('A',(6+i,i),((signs>>((i-2)%3))&1)*2) for i in range(2,8)],32)
    # A changed literal in a side branch can interrupt an adaptive chain.
    audit(8,[('X',(0,7),0),('A',(0,1),0)]+[('A',(i+7,i),0) for i in range(2,7)]
          +[('A',(14,8),0),('A',(15,8),0)],32)
    assert stats['tails'] and stats['adaptive'] and stats['periods']
    print('All stages',dict(stats))
if __name__=='__main__':
    run()
