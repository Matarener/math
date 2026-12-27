"""Finite checks of the exact streaming protocol. Python >=3.10, no packages.
Small tests deliberately use tighter random ranges and explicit maps to
expose collisions. q and f are not implementations of the asymptotic
polynomial families. The arithmetic checks are separate from these tests.
"""
from itertools import product
from collections import defaultdict, Counter
from random import Random
from math import log2,ceil
rnd=Random(22061)
stats=Counter()

def orient(keys,live,q,f):
    # Incidences must be kept with multiplicity!
    bins={(b,f[x,b]) for x in live for b in range(2)}
    G=defaultdict(list)
    for x in keys:
        for b in range(2):
            w=(b,f[x,b])
            if w in bins:
                a=q[x]
                G[a].append(w)
                G[w].append(a)
    bits={}
    seen=set()
    for a in set(q.values()):
        if a in seen:continue
        bits[a]=0
        seen.add(a)
        queue=[(a,None)]
        for z,parent in queue:
            skipped=False
            for y in G[z]:
                if parent==y and not skipped:
                    skipped=True
                    continue
                if y in seen:return None
                seen.add(y)
                queue.append((y,z))
                if isinstance(y,int):bits[y]=1-z[0]
    return bits

def safe(keys,live,q,f,bits):
    group=defaultdict(list)
    for x in keys:
        b=bits[q[x]]
        group[b,f[x,b]].append(x)
    return all(len(v)==1 or not live.intersection(v) for v in group.values())

def exhaustive():
    for k in range(1,5):
        keys=list(range(k))
        for qa in product(range(2),repeat=k):
            q=dict(enumerate(qa))
            for fa in product(range(2),repeat=2*k):
                f={(i,b):fa[2*i+b] for i in keys for b in range(2)}
                for m in range(1,1<<k):
                    live={x for x in keys if m>>x&1}
                    bits=orient(keys,live,q,f)
                    stats["graph_cases"]+=1
                    possible=any(safe(keys,live,q,f,t) for t in product(range(2),repeat=2))
                    if bits is not None:
                        stats["forest"]+=1
                        assert possible and safe(keys,live,q,f,bits)
                    elif possible:stats["cycle_but_safe"]+=1
                    else:stats["impossible"]+=1

def placement(keys):
    # The XOR selector on a forest. Only used on promised keys.
    assert len(keys)==len(set(keys))
    R=2*(1<<max(0,(len(keys)-1).bit_length()))
    while True:
        edge={x:(rnd.randrange(R),R+rnd.randrange(R)) for x in keys}
        G=defaultdict(list)
        for x,(a,b) in edge.items():
            G[a].append((b,x,1));G[b].append((a,x,0))
        val={};dest={}
        for root in G:
            if root in val:continue
            queue=[root];val[root]=0
            for a in queue:
                for b,x,s in G[a]:
                    if x in dest:continue
                    if b in val:break
                    dest[x]=b
                    val[b]=val[a]^s
                    queue.append(b)
                else:continue
                break
            else:continue
            break
        else:
            assert len(set(dest.values()))==len(keys)
            return edge,val,dest

def words(lengths):
    return product(*(range(1<<b) for b in lengths))

def trial(lengths,L):
    Q=len(lengths)
    assert len(L)>0 and Q>=7
    # One address space. Only the position-specific maps are external.
    table=set()
    def addr(*items):
        # Tiny tests use independent 22-bit fields, injective padding.
        assert all(0<=x<2**22 for x in items)
        a=1
        for x in items:a=(a<<22)+x
        return a
    def store(*items):table.add(addr(*items))
    pref=[{w[:j] for w in L} for j in range(Q+1)]
    S=1<<(len(L)-1).bit_length()
    states={():0}
    compress={};project={};selectors={};pairs={};pending={}
    for i in range(1,Q-1):
        X={w+(a,):(s,a) for w,s in states.items() for a in range(1<<lengths[i-1])}
        live={w for w in X if w in pref[i]}
        assert len(set(X.values()))==len(X)
        # Smaller buckets than in the theorem to make the stress test nontrivial.
        while True:
            q={x:rnd.randrange(max(2,4*len(live))) for x in X.values()}
            occupied={q[X[w]] for w in live}
            V={w for w in X if q[X[w]] in occupied}
            if len(V)<=2*S:break
        project[i]=q
        stats["false_survivors"]+=len(V-live)
        if i<=Q-5:
            H={x:rnd.randrange(max(3,4*len(V))) for x in X.values()}
            freq=Counter(H[X[w]] for w in V)
            bad={q[X[w]] for w in V if freq[H[X[w]]]>1}
            compress[i]=H
        else:
            H={x:(x[0]<<lengths[i-1])+x[1] for x in X.values()}
            compress[i]=H
            bad=set()
        for a in occupied-bad:store(0,i,a)
        for a in bad:store(1,i,a)
        W={w for w in V if q[X[w]] in bad}
        states={w:H[X[w]] for w in V-W}
        assert len(set(states.values()))==len(states)
        stats['dead_marked']+=len(W-live)
        if not W:continue
        edge,val,dest=placement([X[w] for w in sorted(W)])
        selectors[i]=edge
        for a,b in val.items():
            if b:store(2,i,a)
        pending[i]={w:dest[X[w]] for w in W} # includes dead!
    # One joint placement per absolute level t, independent of entry time.
    for t in range(3,Q-4):
        valid={}
        for i,old in pending.items():
            if i<=t-2 and (t-i)%2==0:
                for w in pref[t]:
                    if w[:-2] in old:
                        valid[i,w]=(i,old[w[:-2]],*w[-2:])
        edges,_,chosen=placement(list(valid.values()))
        pairs[t]=edges
        for x in valid.values():
            store(3,t,*x)
            if edges[x][1]==chosen[x]:store(4,t,*x)
        for i in pending:
            if i<=t-2 and (t-i)%2==0:
                pending[i]={w:chosen[x] for (ii,w),x in valid.items() if i==ii}
    for i,old in pending.items():
        t=i+2*((Q-i-5)//2)
        for w in L:
            if w[:t] in old:store(5,i,old[w[:t]],*w[t:])
    X={w+(a,):(s,a) for w,s in states.items() for a in range(1<<lengths[-2])}
    live={x for w,x in X.items() if w in pref[Q-1]}
    for _ in range(500):
        q={x:rnd.randrange(max(2,2*len(X))) for x in X.values()}
        f={(x,b):rnd.randrange(max(4,4*len(live))) for x in X.values() for b in (0,1)}
        bits=orient(X.values(),live,q,f)
        if bits is not None:break
    else:raise AssertionError("resampling")
    assert safe(X.values(),live,q,f,bits)
    for a,b in bits.items():
        if b:store(6,a)
    for w in L:
        if w[:-1] in X:
            x=X[w[:-1]]
            b=bits[q[x]]
            store(7,b,f[x,b],w[-1])

    def run(w):
        pos=0
        def probe(time,*items):
            nonlocal pos
            assert pos<time<=Q
            pos=time
            return int(addr(*items) in table)
        s=0
        for i in range(1,Q-1):
            x=(s,w[i-1])
            a=project[i][x]
            if probe(i,0,i,a):
                s=compress[i][x]
                continue
            if i>Q-5 or not probe(i+1,1,i,a):return 0
            e=selectors[i][x]
            b=probe(i+2,2,i,e[0])^probe(i+3,2,i,e[1])
            s=e[b]
            g=(Q-i-5)//2
            for j in range(1,g+1):
                t=i+2*j
                key=(i,s,*w[t-2:t])
                if not probe(t+2,3,t,*key):return 0
                s=pairs[t][key][probe(t+3,4,t,*key)]
            assert 5<=len(w[i+2*g:])<=6
            result=probe(Q,5,i,s,*w[i+2*g:])
            stats['rare_yes' if result else 'rare_last_no']+=1
            return result
        x=s,w[-2]
        b=probe(Q-1,6,q[x])
        result=probe(Q,7,b,f[x,b],w[-1])
        stats['regular_yes' if result else 'regular_last_no']+=1
        return result
    for w in words(lengths):
        assert run(w)==(w in L)
        stats['full_inputs']+=1
    stats['languages']+=1

def numeric():
    from math import lgamma, log
    for n in list(range(96,400))+[512,1024,2048,4096,8192,16384]:
        N=1<<n
        Q=(N+n-1)//n
        u=ceil(n*log2(n))
        D=u+n+4
        assert D+1-lgamma(D+1)/log(2)<-2
        # 16 D^2 (4n) sqrt(2n/N)
        rlog=6+2*log2(D)+log2(n)+.5*(1+log2(n)-n)
        if rlog<-2 and 2+u+n+n*rlog<-2 and u>=9*n:
            stats['checked_large_n']+=1
        assert 12*D<=N
        for left in (5,6,7,8,Q-1,Q-2):
            g=(left-5)//2
            assert left-2*g in [5,6] and 3+2*g<left
            assert 2*g+3<=left-2
    assert stats['checked_large_n']>=5

def backup():
    for n in range(1,81):
        M=2*n+4
        for final in range(1,n+1):
            queue=2*n
            held=previous=0
            for slot in range(1,M+1):
                incoming=n if slot<M else final
                queue+=incoming
                logical=incoming+int(slot<=2*n)
                queue-=logical
                assert 0<=queue<=2*n
                held+=logical
                assert held<=3*(n+1)
                if slot%2:
                    if slot>1:
                        assert previous>0
                        held-=previous
                        previous=0
                elif slot<M:
                    assert previous==0 and held<=2*(n+1)
                    previous=held
                else:assert held==n+final and queue==0 and previous==0
            stats['backup_schedules']+=1

if __name__=='__main__':
    assert __debug__
    exhaustive()
    for widths in [[1]*8,[1]*11,[1]*13,[2]*6+[1],[2]*7]:
        domain=list(words(widths))
        for count in [1,6,14,29]:
            trial(widths,set(rnd.sample(domain,count)))
    numeric()
    backup()
    print(dict(stats))
