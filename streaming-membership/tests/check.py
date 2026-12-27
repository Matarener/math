"""Python 3.10+, no packages. Tests use explicit maps on small sets.
The finite integration tests keep the streaming order and oracle transcript,
but scale the block, epoch and batch lengths independently.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb, factorial, e, log2
from random import Random
from functools import lru_cache
from prior import placement,orient,safe,rnd

rnd.seed(377)
rng=Random(52177)
stats=Counter()
def ceildiv(a,b):return (a+b-1)//b
@lru_cache(None)
def parameters(n,l,t):
    B=1<<l
    goal=factorial(t)*B**t
    a,b=0,t*B
    while b-a>1:
        mid=(a+b)//2
        if mid**t>=goal:b=mid
        else:a=mid
    H=b
    assert a**t<goal<=H**t and comb(H+t,t)>=B**t
    return H,1<<(n-l)

def unrank(t,M,k):
    # Colexicographic combinatorial number system, 0-based elements.
    assert 0<=k<comb(M,t)
    yy=[]
    for j in range(t,0,-1):
        lo,hi=j-1,M
        while hi-lo>1:
            v=(lo+hi)//2
            if comb(v,j)<=k:lo=v
            else:hi=v
        yy.append(lo);k-=comb(lo,j);M=lo
    assert k==0
    return yy[::-1]

def enumerate_word(w,n,l,t):
    H,R=parameters(n,l,t)
    prefix=int(w[:l*t],2)
    y=unrank(t,H+t,prefix)
    # +1 increments and 1-based positions
    c=0
    for i in range(t):
        a=l*t+i*(n-l)
        d=int(w[a:a+n-l],2)
        h=y[i]-(y[i-1] if i else -1)-1
        c+=h*R+d+1
        assert 1<=c<=(H+t)*R
        yield c,a+n-l

def test_enum():
    for n,l,t in [(3,1,3),(4,2,3),(3,1,5),(5,2,3),(2,1,2)]:
        seen=set()
        for x in range(1<<(n*t)):
            w=format(x,'0%db'%(n*t))
            seq=list(enumerate_word(w,n,l,t))
            a=tuple(p for p,j in seq)
            assert list(a)==sorted(set(a)) and a not in seen
            assert all(j<=(i+1)*n+t*l for i,(p,j) in enumerate(seq))
            seen.add(a)
        stats['enumerated_words']+=len(seen)
    # A naive sorted block code wrongly identifies these two inputs.
    assert sorted((0,1))==sorted((1,0))
    for n in [32,64,128,256,512,1024,4096,16384]:
        l=2*(n-1).bit_length();t=n//l
        H,R=parameters(n,l,t)
        cost=(H+t)/(t*(1<<l))
        assert cost>1/e and t*l<=n
        print('n=%5d t=%4d bulk_factor=%.9f'%(n,t,cost))

def route(perm):
    """Output a list (bit index, set of wires that flip)."""
    M=len(perm)
    if M==2:return [(0,{0,1} if perm[0] else set())]
    inv=[0]*M
    for x,y in enumerate(perm):inv[y]=x
    color={}
    for x in range(M):
        if x in color:continue
        q=[x];color[x]=0
        for z in q:
            for p in (z^1,inv[perm[z]^1]):
                if p not in color:color[p]=1-color[z];q.append(p)
                assert color[z]!=color[p]
    first={x for x in range(M) if color[x]!=(x&1)}
    last={y for y in range(M) if color[inv[y]]!=(y&1)}
    inside=[[0]*(M//2) for _ in range(2)]
    for x in range(M):inside[color[x]][x//2]=perm[x]//2
    a,b=map(route,inside)
    layers=[(0,first)]
    for (i,s),(j,z) in zip(a,b):
        assert i==j
        layers.append((i+1,{2*x for x in s}|{2*x+1 for x in z}))
    return layers+[(0,last)]

def test_routing():
    for p in permutations(range(8)):
        a=list(range(8))
        for j,on in route(p):
            a=[x^((x in on)<<j) for x in a]
            assert len(set(a))==8
        assert tuple(a)==p
        stats['permutations']+=1

def bits(k):return ''.join(str(rng.getrandbits(1)) for _ in range(k))
def pieces(w,m):
    return [w[i*len(w)//m:(i+1)*len(w)//m] for i in range(m)]

def filter_stage(A,need,wlen,T):
    # Explicit table on reachable prefix codes, compressed to stress false hits.
    U=[(c,format(x,'0%db'%wlen)) for c in A for x in range(1<<wlen)]
    for _ in range(200):
        q={k:rng.randrange(max(1,T*(1<<wlen))) for k in U}
        ok={q[y] for y in need}
        V=[y for y in U if q[y] in ok]
        if len(V)<=2*T:break
    else:raise AssertionError('resampling')
    stats['false_keys']+=len(V)-len(need)
    return q,ok,V

def integration(L,n,K,F,B,l,t):
    # F tail slots, B backlog also batch length. n small in these tests.
    L=sorted(L)
    S=1<<(len(L)-1).bit_length()
    m=(S-1).bit_length()+4
    N=len(next(iter(L)))
    Q=ceildiv(N,n)
    assert K%B==0 and K>6*m and (Q-F-B)%B==0
    E,residual=divmod(Q-F-B,K)
    tab=set();program=[]
    codes={'':0}
    total=0
    for i in range(E+int(residual>0)):
        length=K if i<E else residual
        a=i*K*n;z=a+length*n
        D=defaultdict(set)
        for w in L:D[codes[w[:a]]].add(w[a:z])
        single={c:next(iter(v)) for c,v in D.items() if len(v)==1 and i<E}
        multi={(c,y) for c,v in D.items() if len(v)>1 or i==E for y in v}
        T=len(multi);total+=T
        assert len(D)==len(codes)
        if i<E:tab.update((i,'branch',c) for c,y in multi)
        else:stats['residual_epochs']+=1
        order=sorted(single)+sorted(set(range(1<<m))-set(single))
        perm=[0]*(1<<m)
        for k,c in enumerate(order):perm[c]=k
        layers=[(0,set())]+route(perm)
        assert len(layers)==2*m
        shape=[]
        for j,(bit,on) in enumerate(layers):
            shape.append(bit)
            tab.update((i,'route',j,x) for x in on)
        for c,y in single.items():
            r=c
            for j,(bit,on) in enumerate(layers):
                r^=((r in on)<<bit)
                for h,p in enumerate(pieces(y[3*n*j:3*n*(j+1)],2)):
                    tab.add((i,'start',j,h,r,p))
            assert r==perm[c] and r<S
            j=6*m
            while j+t<=K:
                for off,_ in enumerate_word(y[j*n:(j+t)*n],n,l,t):
                    tab.add((i,'set',r,j,off))
                j+=t
            for k in range(j,K):tab.add((i,'end',r,k,y[k*n:(k+1)*n]))
        active={(c,''):c for c,y in sorted(multi)}
        batches=[]
        if T:
            for j in range(length//B):
                start=j*B*n
                raw={v:(v,'') for v in active.values()}
                P={(active[c,y[:start]],y[start:start+B*n]) for c,y in multi}
                maps=[]
                for b,p in enumerate(pieces('0'*(B*n),B-4)):
                    low=b*(B*n)//(B-4);hi=low+len(p)
                    need={((c,y[:low]),y[low:hi]) for c,y in P}
                    q,ok,V=filter_stage(list(raw.values()),need,len(p),T)
                    maps.append(q)
                    tab.update((i,'q',j,b,f) for f in ok)
                    raw={k:(k[0][0],k[0][1]+k[1]) for k in V}
                edge,labels,dest=placement(list(raw.values()))
                tab.update((i,'xor',j,v) for v,g in labels.items() if g)
                tab.update((i,'valid',j,dest[x]) for x in P)
                active={(c,y[:start+B*n]):dest[active[c,y[:start]],y[start:start+B*n]] for c,y in sorted(multi)}
                assert max(active.values())<8*S
                batches.append((maps,edge))
        program.append((shape,batches))
        nxt={}
        for w in L:
            c,y=codes[w[:a]],w[a:z]
            nxt[w[:z]]=perm[c] if c in single else 8*S+active[c,y]
        assert len(set(nxt.values()))==len(nxt)
        stats['singleton_prefixes']+=len(single)
        stats['branch_prefixes']+=len(D)-len(single)
        codes=nxt
    assert total<=2*(len(L)-1)+int(bool(residual))*len(L)
    # Tail. Exact before tail, then keep all false survivors in raw form.
    start=(E*K+residual)*n
    A=[(c,'') for c in codes.values()]
    sizes=[];tail_maps=[];debt=B*n
    read=0
    for j in range(F-2):
        extra=min(ceildiv(n,2),debt);debt-=extra
        width=n+extra;sizes.append(width)
        need={((codes[w[:start]],w[start:start+read]),w[start+read:start+read+width]) for w in L}
        q,ok,V=filter_stage(A,need,width,S)
        tab.update(('tail',j,h) for h in ok)
        tail_maps.append(q)
        A=[(c,y+p) for (c,y),p in V]
        read+=width
    assert not debt and read==(Q-2)*n-start
    U=[(c,y+format(x,'0%db'%n)) for c,y in A for x in range(1<<n)]
    P={(codes[w[:start]],w[start:(Q-1)*n]) for w in L}
    for _ in range(1000):
        q={x:rng.randrange(2*len(U)) for x in U}
        f={(x,b):rng.randrange(8*S) for x in U for b in (0,1)}
        sel=orient(U,P,q,f)
        if sel is not None:break
    else:raise AssertionError('tail')
    assert safe(U,P,q,f,sel)
    tab.update(('choose',x) for x,b in sel.items() if b)
    for w in L:
        x=codes[w[:start]],w[start:(Q-1)*n]
        b=sel[q[x]]
        tab.add(('last',b,f[x,b],w[(Q-1)*n:]))
    def run(w):
        time=0
        def ask(slot,available,*key):
            nonlocal time
            assert time<slot<=Q and available<=min(slot*n,N)
            time=slot
            return int(key in tab)
        c=0
        for i,(shape,batches) in enumerate(program):
            s=B+i*K
            a=i*K*n
            if i<E and not ask(s+1,a,i,'branch',c):
                for j,bit in enumerate(shape):
                    if j:c^=ask(s+3*j+1,a+3*j*n,i,'route',j,c)<<bit
                    for h,y in enumerate(pieces(w[a+3*j*n:a+3*(j+1)*n],2)):
                        if not ask(s+3*j+2+h,a+3*(j+1)*n,i,'start',j,h,c,y):return False
                j=6*m
                while j+t<=K:
                    for k,(v,r) in enumerate(enumerate_word(w[a+j*n:a+(j+t)*n],n,l,t)):
                        if not ask(s+j+k+1,a+j*n+r,i,'set',c,j,v):return False
                    j+=t
                for k in range(j,K):
                    if not ask(s+k+1,a+(k+1)*n,i,'end',c,k,w[a+k*n:a+(k+1)*n]):return False
            else:
                for j,(maps,edge) in enumerate(batches):
                    key=c,''
                    r=a+(j+1)*B*n
                    for b,y in enumerate(pieces(w[r-B*n:r],B-4)):
                        if not ask(s+j*B+b+2,r,i,'q',j,b,maps[b][key,y]):return False
                        key=c,key[1]+y
                    x,y=edge[key]
                    side=ask(s+(j+1)*B-2,r,i,'xor',j,x)^ask(s+(j+1)*B-1,r,i,'xor',j,y)
                    c=(x,y)[side]
                    if not ask(s+(j+1)*B,r,i,'valid',j,c):return False
                c+=8*S
        y=''
        for j,h in enumerate(sizes):
            pos=Q-F+j+1
            part=w[start+len(y):start+len(y)+h]
            if not ask(pos,start+len(y)+h,'tail',j,tail_maps[j][(c,y),part]):return False
            y+=part
        x=c,w[start:(Q-1)*n]
        b=ask(Q-1,(Q-1)*n,'choose',q[x])
        return ask(Q,N,'last',b,f[x,b],w[(Q-1)*n:])
    trials=set(L)
    for w in L:
        for j in range(len(w)):
            trials.add(w[:j]+str(1-int(w[j]))+w[j+1:])
        for v in L:
            for j in range(0,len(w),n):trials.add(w[:j]+v[j:])
    trials.update(bits(N) for _ in range(300))
    for x in sorted(trials):
        result=run(x)
        assert result==(x in L)
        stats['accept' if result else 'reject']+=1

if __name__=='__main__':
    assert __debug__
    test_enum()
    test_routing()
    for last in [1,2,3]:
        for B,K,rem in [(8,48,0),(32,64,0),(8,48,40),(32,64,32)]:
            n=3;F=2*B+6
            a,b,c,d=[bits(K*n) for _ in range(4)]
            y=[bits((B+F+rem-1)*n+last) for _ in range(4)]
            L={a+b+c+y[0],a+b+d+y[1],c+b+d+y[2],c+b+d+y[3]}
            integration(L,n,K,F,B,1,3)
    print(dict(stats))
