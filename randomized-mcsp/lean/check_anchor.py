"""Exhaustive masks for small adaptive programs and independent trial arithmetic."""
from random import Random
from itertools import product

rng = Random(417911)
inputs = range(16)
def parity(a, d):
    return bin(a & d).count('1') & 1

def run(p, x):
    reg = [(x >> i) & 1 for i in range(4)]
    trace, replies = [], []
    for kind, dst, args, table in p:
        w = tuple(reg[i] ^ s for i, s in args)
        trace.append(w)
        if kind == 'Q':
            v = (table >> sum(b << i for i,b in enumerate(w))) & 1
            replies.append(v)
        elif kind == 'X':
            v = (w[0] ^ w[1]) ^ table
        else:
            v = (w[0] & w[1]) ^ table
        reg[dst] = v
    return trace, tuple(replies), reg[0]

def test(p):
    data = [run(p, x) for x in inputs]
    Y = [x for x in inputs if data[x][-1]]
    if not Y:
        return [0]*6
    rows = []
    before = len(Y)
    while len(Y) > 1:
        i = next(i for i in range(4) if len({parity(1<<i,x) for x in Y}) == 2)
        groups = [[x for x in Y if parity(1<<i,x)==a] for a in (0,1)]
        Y = min(groups,key=len)
        rows.append(1<<i)
    assert (1<<len(rows)) <= before
    x = Y[0]
    f = [1<<i for i in range(4)]
    active = [d for d in inputs if not any(parity(a,d) for a in rows)]
    B = C = v = q = nonlinear = collapsed = 0
    for j,(kind,dst,args,table) in enumerate(p):
        forms = [f[i] for i,_ in args]
        if kind == 'Q':
            pre = len({y[1][:q] for y in data})
            q += 1
            if len({y[1][:q] for y in data}) > pre:
                rows.extend(forms)
                v += len(forms)
                active = [d for d in active if not any(parity(a,d) for a in forms)]
            f[dst] = 0
            continue
        a,b = forms
        l,r = data[x][0][j]
        pins = {(parity(a,d), parity(b,d)) for d in active}
        k = kind == 'A'
        def change(d):
            u,w = parity(a,d),parity(b,d)
            return (((l^u)&(r^w)) ^ (l&r)) if k else u^w
        linear = all(change(d^e)==(change(d)^change(e)) for d,e in product(active,repeat=2))
        assert linear == (not k or len(pins)<4)
        if not any(u for u,w in pins):
            f[dst] = b if not k or l else 0
        elif not any(w for u,w in pins):
            f[dst] = a if not k or r else 0
        elif all(u==w for u,w in pins):
            f[dst] = a if k and l==r else 0
        elif k:
            B += 1
            rows.append(a)
            active = [d for d in active if not parity(a,d)]
            f[dst] = b if l else 0
        else:
            C += 1
            f[dst] = a^b
        nonlinear += k
        collapsed += k and linear
        assert all(parity(f[dst],d)==change(d) for d in active)
    assert [d for d in active if not parity(f[0],d)] == [0]
    assert B + collapsed == nonlinear
    assert C <= sum(op[0]=='X' for op in p)
    return [1,B,C,v,collapsed,q]

def gen():
    for _ in range(rng.randrange(3,22)):
        k = rng.choice('AQAX')
        ar = rng.randrange(1,4) if k=='Q' else 2
        yield (k,rng.randrange(4),[(rng.randrange(4),rng.randrange(2)) for _ in range(ar)],
               rng.getrandbits(1<<ar) if k=='Q' else rng.randrange(2))

def trial(t,new):
    N,b,R,B,r,G,k,z,D,L = 2**256,2**40,2**29,2**28,512,3,2**230,2**229,1,8
    h,u = 2**230,2**151
    assert 2*N+t < B*(h+1) and 2*(2*N+t+k)*b < (u+1)**2
    T = t+1+4*(N//(R+1)+b+u)+3*(k-z)
    C = D*(2*(b+1)+3+25*(h+k+2*z)+44*T)+6188*L*T
    if new:
        return (5+4*G)*((r+1)*(D*(68*t+63+63*(k+b))+40*C)+56*D*N)<28*D*(r+1)*N
    return (5+4*G)*((r+1)*(D*(20*t+9+9*k)+16*C)+8*D*N)<4*D*(r+1)*N

if __name__=='__main__':
    counts = list(map(sum,zip(*(test(list(gen())) for _ in range(2000)))))
    assert all(counts)
    print("Anchor checks, 2000 programs. Nonempty, B, C, exposed pins, collapsed ANDs, calls", counts)
    for new in (False,True):
        lo,hi=0,2**240
        assert trial(lo,new) and not trial(hi,new) and trial(2**235,new)==new
        while lo+1<hi:
            m=(lo+hi)//2
            if trial(m,new):lo=m
            else:hi=m
        print("New" if new else "Previous","largest passing t for the fixed arithmetic example",lo,lo/2**230)
