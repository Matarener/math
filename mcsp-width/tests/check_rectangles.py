"""Finite checks for the rectangle bound. Python 3.10+, NumPy.

These are consistency tests, not a machine-checked proof. Most asymptotic
parameters are huge. Small examples deliberately use separate parameters.
"""
from itertools import combinations, permutations, product
from math import factorial, exp, log2, ceil
from collections import Counter, defaultdict
from random import Random
import numpy as np
from check_reuse import check, boolvar, Circuit


def correlations():
    # Walsh words are pairwise orthogonal. Check every ordered pair and
    # balanced split in dimension eight, then many variable-partition covers.
    n, mask = 8, 255
    vs = [sum(((i & x).bit_count() & 1) << i for i in range(n)) for x in range(n)]
    for x, y in combinations(vs, 2):
        check((x ^ y).bit_count()*2 == n, "orthogonal")
    cuts = [m for m in range(256) if 2 <= m.bit_count() <= 6]
    count = 0
    for m in cuts:
        for z in range(256):
            same = sum(((v ^ z) & m) == 0 for v in vs)
            check(same <= 5, ("partial list", m, z))
        for x, y in product(vs, repeat=2):
            z = (m & x) | ((mask ^ m) & y)
            check((x^y).bit_count() == (z^x).bit_count()+(z^y).bit_count(), "splice")
            count += 1
    rng = Random(15122026)
    mx = 0
    for _ in range(1000):
        a = [rng.choice(cuts) for j in range(rng.randrange(1, 7))]
        assign = [rng.randrange(len(a)) for x in vs]
        mult = Counter()
        for x, y in product(range(n), repeat=2):
            j = assign[x]
            if j == assign[y]:
                m = a[j]
                mult[(vs[x] & m) | (vs[y] & (mask^m))] += 1
        check(sum(mult.values()) == sum(t*t for t in Counter(assign).values()), "ordered pairs")
        check(len(a)*60*len(mult) >= len(vs)**2, "cover")
        mx = max(mx, max(mult.values()))
    check(mx <= 60, "global multiplicity")
    print(f"Walsh: {count} pairs/cuts; 1000 variable-partition covers, max multiplicity {mx}")


def chain(group, x):
    out = x[group[-1]]
    for i in reversed(range(len(group)-1)):
        out = (x[group[i]] | out) if i % 2 else (x[group[i]] & out)
    return out


def chains(n, d):
    vs = [boolvar(i, n) for i in range(n)]
    mask = (1 << (1 << n)) - 1
    g = n//d
    codes = {}
    for p in permutations(range(n)):
        groups = [p[i:i+d] for i in range(0, n, d)]
        if any(b[-2] > b[-1] for b in groups) or groups != sorted(groups):
            continue
        w = 0
        byvar = {}
        for b in groups:
            t = chain(b, vs)
            w ^= t
            for j in b:
                byvar[j] = set(b)
        check(w not in codes, "distinct chain code")
        codes[w] = byvar
    check(len(codes) == factorial(n)//(2**g*factorial(g)), "chain entropy")
    rng = Random(2026)
    seq = list(codes)
    tests = list(combinations(seq, 2)) if n == 6 else [rng.sample(seq, 2) for _ in range(3000)]
    for f1, f2 in tests:
        h = f1 ^ f2
        indices = [j for j in range(n) if (h ^ (h >> (1<<j))) & (mask ^ vs[j])]
        used = set()
        chosen = []
        for i in indices:
            w = codes[f1][i] | codes[f2][i]
            if not (w & used):
                used |= w
                chosen.append(i)
        check(len(chosen)*4*d*d >= len(indices), "packing")
        prod = 1.
        for j in chosen:
            derivative = (h ^ (h >> (1<<j))) & (mask ^ vs[j])
            prob = 2*derivative.bit_count()/(1<<n)
            check(prob >= 2**(-2*d), "derivative lower")
            prod *= (1-prob)
        corr = abs(1-2*h.bit_count()/(1<<n))
        check(corr <= prod + 1.e-12, "independent derivatives")
        check(corr <= (1-2**(-2*d))**(len(indices)/(4*d*d))+1.e-12, "chain correlation")
    print(f"Chains n={n}, d={d}: {len(seq)} functions; {len(tests)} pair checks")


def walk(m):
    # Multigraph including self-loops and multiple edges. Half lazy.
    n = m*m
    p = np.eye(n)*0.5
    for x, y in product(range(m), repeat=2):
        for a, b in product((-1,1), (0,1)):
            p[m*x+y, m*((x+a*(2*y+b)) % m)+y] += 1/16
            p[m*x+y, m*x+(y+a*(2*x+b)) % m] += 1/16
    check(np.array_equal(p, p.T) and np.all(p.sum(1)==1), "transition matrix")
    lam = np.linalg.norm(p - np.ones_like(p)/n, ord=2)
    check(lam <= (1+5*2**0.5/8)/2 + 1.e-12, "gap")
    gamma = (1-lam**2)/32
    rng = np.random.default_rng(27+m)
    count = 0
    seq = product([-1., 1.], repeat=n) if n <= 4 else 1.-2*rng.integers(2, size=(160,n))
    for row in seq:
        g = np.array(row)
        check(np.linalg.norm((p*g) @ p, ord=2) <= exp(-gamma*(1-g.mean()**2)) + 1.e-12,
              "two-step operator inequality")
        count += 1
    for _ in range(250):
        t = int(rng.integers(3, 22))
        arr = 1.-2*rng.integers(2, size=(t,n))
        out = arr[-1].copy()
        for g in arr[-2::-1]:
            out = g*(p @ out)
        v = 1-arr.mean(axis=1)**2
        bound = exp(-gamma*max(v[1:-1:2].sum(), v[2:-1:2].sum()))
        check(abs(out.mean()) <= bound+1.e-12, "product norm")
        if n == 4 and t <= 7:
            value = 0.
            for path in product(range(n), repeat=t):
                prob = 1/n
                for j in range(t-1):
                    prob *= p[path[j],path[j+1]]
                for j in range(t):
                    prob *= arr[j,path[j]]
                value += prob
            check(abs(out.mean()-value)<1.e-12, "direct enumeration of walks")
    print(f"Walk Z_{m}^2: lambda={lam:.6f}; {count} sign matrices and 250 products")


def selector(r,b,q):
    # Build gates for a concrete packed table. Encoding order is low
    # to high: row, group, position, optional padding bit.
    lens = [(k-1).bit_length() for k in (r,b,q)]
    d = sum(lens) + sum(lens)%2
    c = Circuit(d)
    offset = 0
    def decoder(ell):
        nonlocal offset
        out = []
        for j in range(ell):
            v = offset+j
            neg = c.add(v, v, 3)
            if not j:
                out = [neg, v]
            else:
                out = [c.add(old, new, 8) for new in (neg, v) for old in out]
        offset += ell
        return out
    def anyof(arr):
        x = arr[0]
        for y in arr[1:]:
            x = c.add(x, y, 14)
        return x
    dr, db, dq = [decoder(ell) for ell in lens]
    patt = [c.add(0, 0, 0)]
    for j in range(q):
        patt += [c.add(old, dq[j], 14) for old in patt]
    lib = [[c.add(db[j], sig, 8) for sig in patt] for j in range(b)]
    rng = Random(145)
    data = [[rng.randrange(1 << q) for _ in range(b)] for _ in range(r)]
    outs = []
    for i in range(r):
        row = anyof([lib[j][data[i][j]] for j in range(b)])
        outs.append(c.add(row, dr[i], 8))
    root = anyof(outs)
    if offset < d:
        root = c.add(root, offset, 4)  # keep if padding bit is 0
    actual = c.truth()[root]
    for a in range(1<<d):
        tmp, fields = a, []
        for ll in lens:
            fields.append(tmp % (1<<ll))
            tmp >>= ll
        i,j,k = fields
        expected = int(not tmp and i<r and j<b and k<q and (data[i][j] >> k)&1)
        check(((actual>>a)&1) == expected, ("selector",a,i,j,k,tmp))
    check(len(c.gates) <= r*(b+20)+(b+1)*(1<<q)+8*(b+q+d), "selector cost")
    print(f"Packed {r}x{b}x{q}: {len(c.gates)} gates, {1<<d} addresses")


def parameters():
    count = 0
    for n in (512, 1024, 2048, 4096, 16384, 100000):
        for u in (n//8, n//4, n//2, 3*n//4):
            if u < 128:
                continue
            mu = u/n
            s = 1 << u
            q = u-ceil(6*log2(u))
            b = u
            t = int(min(1/16, (1/mu-1)/16)*u)
            r = (s*(u-1))//(u*t*(b+20))
            raw = sum((a-1).bit_length() for a in (r,b,q))
            d = raw + raw%2
            check(d+4*(t-1)<=n, "walk seed")
            check(r*b*q <= (1<<d) <= 16*r*b*q, "padding")
            check(t*(r*(b+20)+(b+1)*(1<<q)+8*(b+q+d)+400*d) <= s, "budget")
            count += 1
    print(f"Parameter budgets: {count} large integer cases (without building huge circuits)")


if __name__=="__main__":
    correlations()
    for n,d in [(6,3),(8,4)]:
        chains(n,d)
    for n in (2,4,8):
        walk(n)
    selector(6,3,5)
    selector(16,5,7)
    parameters()
    print("All rectangle checks passed.")
