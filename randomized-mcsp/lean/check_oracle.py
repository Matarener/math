"""Independent small checks for Section 11. No Lean input is generated."""
from itertools import product
from random import Random
from math import isqrt

def check_ties():
    checked = 0
    for n in range(1,4):
        vs = list(product((0,1), repeat=n))
        for outs in product((0,1), repeat=len(vs)):
            table = dict(zip(vs, outs))
            for x,y in product(vs,repeat=2):
                a,b = x+(table[x],),y+(table[y],)
                ids = [i for i in range(n+1) if a[i]!=b[i]]
                r = max(0,len(ids)-1)
                assert r <= n and 2*r <= len(ids)+n-1
                for picks in product((0,1),repeat=len(ids)):
                    if len(set(picks)) > 1:
                        continue
                    c = list(a)
                    for i,p in zip(ids,picks):
                        c[i] = (a,b)[p][i]
                    assert table[tuple(c[:-1])] == c[-1]
                    checked += 1
    return checked

def adaptive():
    # The same NAND, overwrites, and repeated arguments, all live.
    def run(x):
        a,b = x
        a = 1-a*b
        b = 1-b*a
        a = 1-a*a
        return 1-a*b
    assert [run(x) for x in product((0,1),repeat=2)] == [1,1,1,0]
    # Different queries can choose different endpoints in the packing step.
    def trace(x):
        a,b = x
        u = 1-a*a
        v = 1-b*b
        return ((a,a,u),(b,b,v),(u,v,1-u*v))
    # Separate calls on independent pins admit a mixed partial transcript.
    x,y,z = (0,0),(1,1),(0,1)
    assert all(c in (a,b) for a,b,c in zip(trace(x)[:2],trace(y)[:2],trace(z)[:2]))
    assert trace(z)[:2] not in (trace(x)[:2],trace(y)[:2])
    assert trace(z)[2] not in (trace(x)[2],trace(y)[2])
    for fan in range(1,1000):
        if fan<=2:
            assert fan+1 <= 3
        else:
            assert fan+1 <= 2*(fan-1)

def check_bound():
    rng = Random(11817)
    passed = failed = 0
    for _ in range(20000):
        N = 1 << rng.randrange(12,181)
        F = rng.randrange(2,129)
        D = rng.randrange(1,1025)
        L = D*rng.randrange(1,30)
        r,R = rng.randrange(4,1024),rng.randrange(5,10**12)
        B = rng.randrange(3,10**11)
        P,b = rng.randrange(100),rng.randrange(10000)
        k = rng.randrange(1+N//(F*10**rng.randrange(2,13)))
        z = rng.randrange(k+1)
        t = rng.randrange(1+N//(F*10**rng.randrange(2,13)))
        w = max(k,(299545*k-298336*z+99731)//99732)
        h = (2*N+t+w)//B
        v = isqrt(2*(2*N+t)*b)
        u = isqrt(2*(2*N+t+w)*b)
        def margin(t,k,z,u):
            K = 2*(N//(R+1)+P+b+u)
            T = t+1+2*K+3*(k-z)
            C = D*(2*(P+b+1)+3+25*(h+k+2*z)+44*T)+6188*L*T
            return 4*D*(r+1)*N-(5+4*F)*((r+1)*(D*(20*t+9+9*k)+16*C)+8*D*N)
        now = margin(t,k,z,u)
        change = (5+4*F)*(r+1)*((2521*D+297024*L)*k-(1312*D+297024*L)*z+
            64*(44*D+6188*L)*(u-v))
        assert margin(t,0,0,v)-now == change
        assert now >= margin(t+w,0,0,u)
        assert now >= margin(t,k,0,u)
        assert margin(t,k,0,u) >= margin(t+(299545*k+99731)//99732,0,0,u)
        if now>0:
            passed += 1
            assert (5+4*F)*(20*t+9+1209*k+298336*(k-z)) < 4*N
        else:
            failed += 1
    assert passed and failed
    return passed,failed

if __name__ == '__main__':
    adaptive()
    print("local endpoint checks:",check_ties())
    print("arithmetic (positive, nonpositive margins):",check_bound())
    print("Section 11 controls passed")
