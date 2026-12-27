"""Integer accounting for the construction (divide out S throughout).
Python 3.10+, no third-party packages. Only printed ratios use floating point.
"""
from check import parameters,ceildiv
from math import log2

def test(n):
    N=1<<n
    u=n*(n-1).bit_length()
    m=u+4;Q=ceildiv(N,n)
    D=32;K=1<<(2*n//3)
    P=(Q-D-128)//D*D
    E,r=divmod(P,K)
    F=Q-P-D
    last=N-(Q-1)*n
    assert E and K%D==r%D==0 and K>6*m
    assert 128<=F<=159 and 1<=last<=n
    debt=D*n;tot=P*n
    for i in range(1,F-1):
        x=min((n+1)//2,debt)
        debt-=x;tot+=n+x
        assert tot+debt==(P+D+i)*n
        if i>=2*D:assert not debt
    assert debt==0 and tot+n+last==N
    ell=2*(n-1).bit_length()
    t=n//ell;H,R=parameters(n,ell,t)
    G=(H+t)*R
    groups,suffix=divmod(K-6*m,t)
    assert groups>0 and t*ell<=n
    assert all(t*ell+i*(n-ell)<=i*n+n for i in range(1,t+1))
    bulk=E*groups*G
    c=1<<ceildiv(3*n,2)
    init=E*(16+16*(2*m-1)+16*4*m*c+suffix*N)
    p=ceildiv(8*n,7)
    assert 28*p>=32*n
    # 28 filters at most 8T*2^p each. Both label arrays together
    # use <=8T cells per side, final validity array <=16T.
    branching=3*(K//D)*(28*8*(1<<p)+32)
    z=(n*n-1).bit_length()
    tail=(F-2)*8*c+4*N+2*(N>>z)*N
    assert 2*(N>>z)*n*n<=2*N
    d=u+n+4
    # log2 beta = log2(16 d^2 * 2^(1+z)) + (z-n)/2
    # Certify beta <= 1/4 and 2SN * beta^n <= 1/4 via integer bounds.
    log2beta2=2*(5+2*(d-1).bit_length()+z)+z-n
    if n>=256:
        assert log2beta2<=-4 and 2*(1+u+n)+n*log2beta2<=-4
    A=bulk+init+branching+tail
    print(f"{n:6d} {F:4d} {last:6d} {bool(r)!s:>8} {G/(t*N):.9f} {A/(Q*N):.9f} {log2beta2/2:8.1f}")

if __name__=="__main__":
    assert __debug__
    print("     n    F   last residual    G/(t*N)     A_bound/(QSN) log2beta_bound")
    for n in [64,128,129,255,256,257,511,512,513,1024,2048,4096,8192,16384]:
        test(n)
