"""Exact small instance of Sections 8-9. No asymptotic inference."""
from fractions import Fraction
from itertools import combinations


def span(rows):
    vectors = {0}
    for x in rows:
        vectors |= {x ^ y for y in vectors}
    return vectors


def parity(x):
    return x.bit_count() % 2


def check():
    # Truth tables on three address bits. Include products of raw
    # variables and one gate whose input depends on an earlier AND.
    one = 255
    x, y, z = [sum(((i >> j) & 1) << i for i in range(8)) for j in range(3)]
    pairs = [(x, y), (x, z), (y, z), (x & y, z), (x, 0), (y, 0), (z, 0)]
    m = len(pairs)
    # Small systematic simplex code, all nonzero linear forms as columns.
    # This toy code is not the positive-rate family used in the proof.
    cols = list(range(1, 1 << m))
    base = [sum(((c >> i) & 1) << j for j, c in enumerate(cols)) for i in range(m)]
    assert all((row >> ((1 << i) - 1)) & 1 for i, row in enumerate(base))
    products = [a & b for i, a in enumerate(base) for b in base[i:]]
    # A nonzero multilinear polynomial of degree <= 2 on m bits has
    # weight >= 2^(m-2): fixing the variables outside a largest monomial
    # leaves its coefficient 1. Every product vanishes at zero.
    mindist = 1 << (m - 2)
    assert min(w.bit_count() for w in products) == mindist
    delta = Fraction(mindist, len(cols))

    def encode(side, col):
        v = 0
        for i, pair in enumerate(pairs):
            if (col >> i) & 1:
                v ^= pair[side]
        return v

    signals = [(encode(0, c), encode(1, c)) for c in cols]
    V = span([one] + [t for a, b in signals for t in (a, b, a & b)])
    assert len(V) == 256  # every linear functional is a unique parity mask
    for indices in combinations(range(8), 3):
        mask = sum(1 << j for j in indices)
        assert len({v & mask for v in V}) == 8

    # Compute the distribution directly by counting all triples j,u,v.
    mass = [0] * 256
    for a, b in signals:
        U = span([one, a, b])
        for u in U:
            for v in U:
                mass[one ^ (u & v)] += 64 // (len(U) ** 2)
    assert sum(mass) == len(cols) * 64
    non_eval = []
    for mask in range(256):
        value = Fraction(sum(w * (-1) ** parity(mask & i)
                             for i, w in enumerate(mass)), sum(mass))
        if mask.bit_count() == 1:
            assert value == Fraction(-1, 2)
            continue
        if parity(mask):
            errors = sum(parity(mask & a & b) ^ (parity(mask & a) & parity(mask & b))
                         for a, b in signals)
            assert errors >= mindist
        else:
            assert value >= 0
        assert value >= Fraction(-1, 2) + delta / 4
        non_eval.append(value)
    print("Exact toy spectrum: 256 characters, 8 evaluations at -1/2,",
          "other minimum", min(non_eval), "certified gap at least", delta / 4)


if __name__ == "__main__":
    assert __debug__
    check()
