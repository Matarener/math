"""Independent finite checks for the direct gate and port accounting."""
from random import Random
from itertools import product

rng = Random(250516)
inputs = list(product(range(2), repeat=4))
totals = [0] * 5

def wire():
    return rng.randrange(4), rng.randrange(2)

def read(st, w):
    return st[w[0]] ^ w[1]

def check(ops, out):
    def run(x, override=None):
        st, trace, replies = list(x), [], []
        for op, dst, pins, table in ops:
            args = tuple(read(st, w) for w in pins)
            trace.append(args)
            if op == 'Q':
                idx = sum(a << j for j, a in enumerate(args))
                val = (table >> idx) & 1 if override is None else override[len(replies)]
                replies.append(val)
            else:
                a, b = args
                val = (a & b) if op == 'A' else (a ^ b)
            st[dst] = val
        return trace, replies, read(st, out)

    rows = [run(x) for x in inputs]
    classes = [()] * len(rows)
    expose, marked = [], [False] * 4
    q = v = X = A = sx = sa = twice = dx = ports = F = direct = 0
    for i, (op, dst, pins, _) in enumerate(ops):
        m = sum(marked[w[0]] for w in pins)
        if op == 'Q':
            new = [c + (row[1][q],) for c, row in zip(classes, rows)]
            if len(set(new)) > len(set(classes)):
                expose.append(i)
                v += len(pins)
                ports += len(pins) - m
                F += m
                direct += m
            classes, q = new, q + 1
        else:
            F += m
            twice += m == 2
            if op == 'A':
                sa += m > 0
                A += 1
                ports += 2 - m
            else:
                X += 1
                sx += m > 0
                dx += m == 2
        marked[dst] = op == 'Q'
    ports += 1 - marked[out[0]]
    direct += marked[out[0]]
    F += marked[out[0]]
    assert F == sx + sa + twice + direct
    assert F <= v + 1 + 2*(sx+sa)
    assert ports == 2*A + v + 1 - F + sx + dx
    R = 4*X + 9*(2*A+v+1) - 4*(X-sx) - 9*ports
    assert 2*F <= R == 9*F - 5*sx - 9*dx <= 9*F
    assert dx or R >= 4*F
    def key(row):
        return tuple(row[0][i] for i in expose), row[2]
    for anchor in rows:
        for y, row in zip(inputs, rows):
            special = key(run(y, anchor[1]))
            assert (special == key(anchor)) == (key(row) == key(anchor))
            totals[4] += special != key(row)
    for i, n in enumerate([twice, dx, q-len(expose), direct]):
        totals[i] += n

for _ in range(500):
    ops = []
    for _ in range(rng.randint(5, 23)):
        op = rng.choice('QQAX')
        d = rng.randrange(4) if op == 'Q' else 2
        ops.append((op, rng.randrange(4), [wire() for _ in range(d)], rng.getrandbits(1 << d)))
    check(ops, wire())
assert all(totals)
print('PASS 500 programs, 128000 ordered pairs')
print('Two-mark gates, two-mark XORs, dependent calls, marked exposed/output pins, unequal global outputs of trace programs', totals)
