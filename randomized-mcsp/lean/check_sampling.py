"""Finite controls for the sampling argument, independent of Lean.
Standard library only. This example tests distributional identities,
without claiming to satisfy the asymptotic threshold inequalities."""
from itertools import combinations, product
from collections import Counter
from math import comb

n, s = 3, 2
N = 1 << n
cube = set(range(1 << N))
full = (1 << N) - 1
raw = [sum(((i >> j) & 1) << i for i in range(N)) for j in range(n)]
base = [0, full] + raw + [x ^ full for x in raw]

def gate(x, y, t):
    pieces = (~x & ~y, ~x & y, x & ~y, x & y)
    return sum(v & full for j, v in enumerate(pieces) if (t >> j) & 1)

def next_values(pool):
    return {gate(x, y, t) for x, y, t in product(pool, pool, range(16))}

one = next_values(base)
A = set(one)
for x in one:
    A.update(next_values(base + [x]))
assert set(base) <= one <= A < cube

# Independent postfix interpretation. Reuse the earlier gate on either port.
def unpack(ops, refs):
    it = iter(refs)
    memo, stack = [], []
    for t in ops:
        if t is None:
            stack.append((memo + base)[next(it)])
        else:
            y, x = stack.pop(), stack.pop()
            memo.insert(0, gate(x, y, t))
            stack.append(memo[0])
    assert len(stack) == 1 and next(it, None) is None
    return stack[0]

decoded = set(base)
for x, y, t in product(range(len(base)), range(len(base)), range(16)):
    decoded.add(unpack([None, None, t], [x,y]))
    for z, u in product(range(len(base)+1), range(16)):
        decoded.add(unpack([None, None, t, None, u], [x,y,z]))
assert decoded == A

V = {0, full}
for x in raw:
    V |= {y ^ x for y in V}
assert len(V) == 16 and V <= A
def uniform(X):
    return all({x ^ y ^ z for x in X} == X for y in X for z in X)
def exact(X, width):
    for k in range(width+1):
        for mask in combinations(range(N), k):
            histogram = Counter(tuple((x >> i) & 1 for i in mask) for x in X)
            assert len(histogram) == 2**k
            assert set(histogram.values()) == {len(X)//(2**k)}
assert uniform(V)
exact(V, 3)
for f in sorted(cube):
    exact({f ^ v for v in V}, 3)

# Global periods, local tests and worst-case error in both directions.
R = r = 2
masks = {x for x in cube if bin(x).count("1") <= R}
assert len(masks) == sum(comb(N,k) for k in range(R+1))
pairs = []
for v in masks - {0}:
    witnesses = [x for x in cube if ((x ^ v) in A) != (x in A)]
    assert witnesses
    x = min(witnesses)
    pairs += [x,x^v]
tests = {x ^ v for x in A for v in masks} | set(pairs)
assert A <= tests
volume = lambda r: (r+1)*N**r
count = 2**(6*s+2)*(s+2)*(s+2*n+2)**(s+1)
bound = count*volume(R)+2*volume(r)
assert len(A) <= count and len(tests) <= bound

# Include a wrong answer at each one of the 256 distinct inputs.
# A heavy correct seed supplies the remaining multiplicity.
seeds = {None:bound+1, **{x:1 for x in cube}}
def accept(seed, x):
    return (x in A) != (seed == x)
for x in cube:
    assert sum(w for seed,w in seeds.items() if accept(seed,x) != (x in A)) == 1
good = {z:w for z,w in seeds.items() if all(accept(z,x) == (x in A) for x in tests)}
assert 0 < sum(good.values()) and sum(seeds.values()) - sum(good.values()) <= bound
for z in good:
    assert {x for x in V if accept(z,x)} == V
    exact({x for x in V if accept(z,x)}, 3)

# At equality in the union bound for V all realizations fail.
assert all(not uniform(V - {z}) for z in V)
assert all(sum(not accept(z,x) for z in V) == 1 for x in V)
# Conditioning on acceptance before fixing a particular seed can look uniform.
assert len({sum(accept(z,x) for z in V) for x in V}) == 1

# A correct fixed seed can be wrong outside a smaller prescribed test set.
short = A | set(pairs)
outside = cube - short
assert outside
for z in outside:
    assert all(accept(z,x) == (x in A) for x in short)
    assert accept(z,z) and z not in A
    assert {x for x in V if accept(z,x)} == V

# Affine planes give nontrivial patch intersections. Test all 70 four-sets.
strict = 0
for cols in combinations(range(N),4):
    patch = sum(1<<i for i in cols)
    L = [f for f in cube if f & ~patch == 0]
    projected = {v & patch for v in V}
    slices = [{x for x in A if ((x^f)&patch) in projected} for f in L]
    assert sum(map(len,slices)) == len(A)*len(projected)
    assert min(map(len,slices))*len(L) <= len(A)*len(V)
    strict += min(map(len,slices)) < len(A)
assert strict == 14
print(f"PASS n={n} s={s} MCSP size={len(A)} masks={len(masks)} tests={len(tests)}")
print("PASS 256 translates, three-wise counts, two-sided errors, 16 deletion controls")
print(f"PASS {len(outside)} imperfect good seeds on the smaller test set, {strict}/70 nontrivial patches")
