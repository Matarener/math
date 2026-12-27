"""Finite checks for the XOR-only lemma in Section 7. Python 3.10+."""
from itertools import combinations
from collections import Counter

def circuits(n, forms, edges=()):
    yield forms, edges
    if len(edges) == 3:
        return
    for i,j in combinations(range(len(forms)),2):
        h = forms[i] ^ forms[j]
        if h not in forms:
            yield from circuits(n, forms+[h], edges+((i,j),))

def check(n, forms, edges, ports, count):
    degrees = [0]*len(forms)
    for i,j in edges:
        degrees[i] += 1
        degrees[j] += 1
    for i in ports:
        degrees[i] += 1
    if not all(degrees):
        return
    k = len(ports)
    S = len(edges)
    J = sum(d-1 for d in degrees[n:])
    assert sum(degrees[:n]) == S+k-J
    assert sum(d-1 for d in degrees) == S-n+k
    def changes(w):
        return [(v&w).bit_count()%2 for v in forms]
    masks = [(w,changes(w)) for w in range(1,1<<n)]
    r = min((w.bit_count()-1 for w,c in masks if not any(c[i] for i in ports)),default=n)
    if r < 2:
        return
    count['networks'] += 1
    count['with internal reuse'] += J>0
    count['nontrivial kernel'] += r<n
    count['direct query'] += min(ports)<n
    for w,c in masks:
        D = w.bit_count()
        Dw = sum((d-1)*b for d,b in zip(degrees,c))
        t = sum(c[i] for i in ports)
        a = sum(c[i]*c[j] for i,j in edges)
        assert Dw == 2*a-D+t
        assert (D-a-t)*(r+1) <= D
        assert (D-t-Dw)*(r+1) <= 2*D
        count['masks'] += 1
    assert (J-4*(S-2*n)-8*k)*(r+1)<=8*n
    # Compute the actual parity rows of the XOR trees and the direct ports.
    rows = [1<<i for i in ports if i<n]
    direct = [1<<i for i in range(n)]
    for g,(i,j) in enumerate(edges,n):
        z = direct[i]^direct[j]
        if degrees[g]>1 or g in ports:
            rows.append(z)
            z = 0
        direct.append(z)
    assert len(rows)<=k+J
    cols = [tuple(j for j,row in enumerate(rows) if row>>i&1) for i in range(n)]
    assert all(cols) and len(set(cols))==n
    m = sum(d==2 for d in degrees[:n])
    assert m >= n-(S-2*n)-3*k-J
    F = 2+n**(1/(r//2))
    assert m <= F*len(rows)+1e-10
    assert S+2.25*k >= 2*n+n/(5+4*F)-2*n/(r+1)-1e-10
    for w,c in masks:
        if not any((w&row).bit_count()%2 for row in rows):
            assert not any(c[i] for i in ports)
            assert w.bit_count()>r

def main():
    count = Counter()
    for n in range(2,6):
        for forms,edges in circuits(n,[1<<i for i in range(n)]):
            for k in range(1,4):
                for ports in combinations(range(len(forms)),k):
                    check(n,forms,edges,ports,count)
    # Larger examples with distance equal to cycle length and m=n.
    for n in range(4,15):
        edges=tuple((i,(i+1)%n) for i in range(n))
        forms=[1<<i for i in range(n)]
        forms += [forms[i]^forms[j] for i,j in edges]
        check(n,forms,edges,tuple(range(n,2*n)),count)
    print(dict(count))

if __name__=='__main__':
    main()
