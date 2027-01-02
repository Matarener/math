"""Independent finite checks. Only Python 3.9+ and the standard library."""
from itertools import combinations, combinations_with_replacement
from math import isqrt


def wt(x):
    return bin(x).count("1")


def networks(n, remaining, forms, gates=()):
    yield forms, gates
    if remaining:
        for a, b in combinations_with_replacement(range(len(forms)), 2):
            yield from networks(n, remaining - 1, forms + (forms[a] ^ forms[b],),
                                gates + ((a, b),))


def verify(n, forms, gates, ports):
    k = len(ports)
    s = len(gates)
    changes = [[wt(x & f) % 2 for f in forms] for x in range(1 << n)]
    outputs = [sum(row[i] for i in ports) for row in changes]
    r = min([wt(x)-1 for x in range(1, 1 << n) if not outputs[x]] + [n+1])
    if r < 2:
        return 0, 0
    j = r // 2
    factor = next(f for f in range(1, n+2) if f**j > n)
    y = 5 + 4*factor
    assert (4*s + 9*k - 8*n)*y*(r+1) + 8*n*y >= 4*n*(r+1)
    # The next checks are for live networks with nontrivial gate forms only.
    use = [ports.count(i) + sum(g.count(i) for g in gates) for i in range(len(forms))]
    if min(use) == 0 or any(wt(f) < 2 for f in forms[n:]):
        return 1, 0
    J = sum(c-1 for c in use[n:])
    expected = 0
    for x, row in enumerate(changes):
        D = wt(x)
        Dw = sum(v*(a-1) for v, a in zip(row, use))
        e = sum(row[i]*row[j] for i, j in gates)
        assert Dw + D == 2*e + outputs[x]
        assert (r+1)*(Dw+outputs[x]-D) + 2*D >= 0
        expected += 3**D * Dw
    assert 16*expected <= 4**n * (12*(s-n+k) - 3*J)
    assert (r+1)*(J-4*(s-2*n)-8*k) <= 8*n
    return 1, 1


def main():
    total = valid = live = 0
    for n, depth in [(2, 3), (3, 2), (4, 2)]:
        forms = tuple(1 << i for i in range(n)) + (0,)
        for rows, gates in networks(n, depth, forms):
            for k in range(1, n+1):
                for ports in combinations(range(len(rows)), k):
                    total += 1
                    a, b = verify(n, rows, gates, ports)
                    valid += a
                    live += b
        # Exclude the unused zero sentinel for the fan-out checks.
        for rows, gates in networks(n, depth, forms[:-1]):
            for ports in combinations(range(len(rows)), n):
                total += 1
                a, b = verify(n, rows, gates, ports)
                valid += a
                live += b
    assert live and valid > live
    print("Networks with output choices", total, "distance-qualified", valid,
          "live with nontrivial gates", live)
    # Exact arithmetic only. No claim of a matching MCSP construction.
    N, B, R, b, r, F, D, L = 2**256, 2**28, 2**29, 2**40, 512, 3, 1, 8
    q = 2**231
    h, u = (2*N+q-1)//B, isqrt(2*(2*N+q)*b)
    K = 2*(N//(R+1)+b+u)
    assert F**(r//2) > N and max(K, b+1, h) <= q
    assert 4*(5+4*F) <= r+1 and 160000*(5+4*F)*L*q <= D*N
    print("Numerical threshold passed for N=2^256 and q=2^231")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
