"""Independent finite checks for the Section 4 companion. Python 3.9+, no packages."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

TRIPLES = list(product((0, 1), repeat=3))


def columns(cells):
    return [sum((k ^ (a & x) ^ (b & y)) << i for i, (x, y) in enumerate(cells))
            for k, a, b in TRIPLES]


def shifts(cells):
    rows = columns(cells)
    full = (1 << len(cells)) - 1
    return Counter(full ^ (u & v) for u, v in product(rows, repeat=2))


def sign(i):
    return 1 - 2 * (bin(i).count("1") % 2)


def local_check():
    counts = Counter()
    for n in range(1, 5):
        for cells in product(list(product((0, 1), repeat=2)), repeat=n):
            noise = shifts(cells)
            assert sum(noise.values()) == 64
            assert len(set(noise_for_u := columns(cells))) in (2, 4, 8)
            assert len(set(Counter(noise_for_u).values())) == 1
            for f in range(1 << n):
                picked = [c for i, c in enumerate(cells) if (f >> i) & 1]
                a = sum(x for x, _ in picked) % 2
                b = sum(y for _, y in picked) % 2
                c = sum(x*y for x, y in picked) % 2
                if len(picked) % 2:
                    expected = -8 if c != a*b else -32
                else:
                    expected = 16 if a or b or c else 64
                observed = sum(k * sign(f & mask) for mask, k in noise.items())
                assert expected == observed
                counts[observed] += 1
    return dict(sorted(counts.items()))


def cube_check():
    # Three distinct cells. The non-coordinate odd row fails the only test.
    noise = shifts([(0, 0), (0, 1), (1, 0)])
    eq = 0
    for table in range(256):
        f = [1 - 2*((table >> x) & 1) for x in range(8)]
        cs = [Q(sum(f[x]*sign(x & (1 << i)) for x in range(8)), 8) for i in range(3)]
        eta = 1 - sum(c*c for c in cs)
        err = (1 - max(map(abs, cs)))/2
        corr = Q(sum(n*f[x]*f[x ^ y] for x in range(8) for y, n in noise.items()), 8*64)
        assert corr >= -Q(1, 2) + Q(3, 8)*eta
        assert 2*err <= 13*eta
        if eta and corr == -Q(1, 2) + Q(3, 8)*eta:
            eq += 1
    assert eq > 0
    # Explicit equality witness with eta=1. A larger universal gap fails here.
    assert sum(k*sign(y) for y, k in noise.items()) == -8
    return eq


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    print("Local character checks by signed block sum", local_check())
    print("All 256 sign functions passed. Nonzero-residual equality cases", cube_check())
