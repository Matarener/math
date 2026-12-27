"""Finite validation for related schedules and syntactic read-once arguments.

Python >=3.10. No third-party modules. Probabilities for colorings are
computed exactly on small inputs. No search over large circuits is made.
"""
from itertools import product, combinations, permutations
from math import log2
from random import Random
from collections import defaultdict, Counter
from fractions import Fraction
from check_reuse import check


def colored_pairs(n, schedule, block):
    pieces = [schedule[i:i+block] for i in range(0, len(schedule), block)]
    sets = [{j for j, sub in enumerate(pieces) if i in sub} for i in range(n)]
    count = len(pieces)
    for s in sets:
        if not s:
            s.add(count)
            count += 1
    expected = sum(Fraction(1, 1 << (len(x)+len(y))) for x in sets for y in sets if not(x&y))
    if count <= 14:
        seen = 0
        best = 0
        for bits in range(1 << count):
            red = sum(all((bits>>i)&1 for i in x) for x in sets)
            blue = sum(all(not ((bits>>i)&1) for i in x) for x in sets)
            seen += red*blue
            best = max(best, red*blue)
        check(Fraction(seen, 1<<count) == expected, "color average")
        check(best >= expected, "color maximum")
    return float(expected)


def schedule_checks():
    rng = Random(20261215)
    small = 0
    for n in (4, 6, 8):
        for _ in range(40):
            length = rng.randint(n, 2*n)
            data = [rng.randrange(n) for _ in range(length)]
            colored_pairs(n, data, rng.randint(2, 4))
            small += 1
    large = 0
    for n in (128,256,512):
        for k in (1,2,3):
            for missing in (0,1):
                schedule = list(range(n-missing))
                schedule += [rng.randrange(n-missing) for _ in range(n*k-len(schedule))]
                rng.shuffle(schedule)
                block = int(n//(8*k*k))
                t = (len(schedule)+block-1)//block
                check(t <= 16*k**3+1, "piece count")
                expected = colored_pairs(n, schedule, block)
                check(expected >= n*n/(4**k*4), "universal estimate")
                large += 1
    print(f"Coloring lemma: {small} small schedules, {large} larger schedules")


def image(src, off, basis):
    word = off
    for i, col in enumerate(basis):
        if (src>>i)&1:
            word ^= col
    return word


def affine_checks():
    # Enumerate all affine bijections on F_2^3. Each fixed pair of input
    # positions must hit every ordered distinct pair equally often.
    scores = [Counter() for y in range(4)]
    samples = 0
    mats = []
    for col in permutations(range(1,8),3):
        if len({image(i,0,col) for i in range(8)}) != 8:
            continue
        for off in range(8):
            mats.append((off,col))
            samples += 1
            for y in range(4):
                scores[y][image(2*y,off,col),image(2*y+1,off,col)] += 1
    check(samples == 1344, "affine order")
    for hist in scores:
        check(len(hist) == 56 and set(hist.values()) == {24}, "affine pair symmetry")
    print(f"Affine maps: all {samples} bijections on F_2^3, each ordered image 24 times")
    return mats


def layout_check(mats):
    rng = Random(1220)
    tests = total = 0
    for off, col in mats:
        labels = [(image(2*i,off,col),image(2*i+1,off,col)) for i in range(4)]
        colors = [rng.randrange(3) for _ in range(8)]  # P, Q, exterior
        divide = {i for i,(v,w) in enumerate(labels) if {colors[v],colors[w]} == {0,1}}
        # Arbitrary boundary state records. Pairs agreeing on the other
        # labels and record can be spliced. Check both counting and
        # injectivity of all resulting words, including across classes.
        r = rng.randint(1,4)
        classes = defaultdict(list)
        for theta in product((0,1),repeat=4):
            raw = [None]*8
            for i,(v,w) in enumerate(labels):
                raw[v] = raw[w] = theta[i]
            fixed = tuple(theta[i] for i in range(4) if i not in divide)
            classes[fixed, rng.randrange(r)].append(raw)
        seen = set()
        for seq in classes.values():
            for x,y in product(seq, repeat=2):
                check(all(x[i] == y[i] for i in range(8) if colors[i] == 2), "common exterior")
                z = tuple(x[i] if colors[i] == 0 else y[i] for i in range(8))
                check(z not in seen, "pair injectivity")
                seen.add(z)
                total += 1
        check(len(seen)*r >= (1 << (4+len(divide))), "crossed count")
        tests += 1
    print(f"Two copies: {tests} classified examples, {total} injective crossed pairs")


def anchor_check():
    # Restricted paths arriving at a common vertex. All splicings satisfy
    # the syntactic bound by construction, even for inconsistent tests.
    rng = Random(45)
    n = 16
    domain = set(range(n))
    tests = 0
    for _ in range(500):
        A = set(rng.sample(range(n),n//2))
        B = domain-A
        Q = B - {rng.choice(sorted(B))}
        M = B-Q
        paths = []
        for _ in range(60):
            i = rng.choice(sorted(B))
            j = rng.choice(sorted(A))
            p = (A - {rng.choice(sorted(A))}) | {i}
            q = (B - {rng.choice(sorted(B))}) | {j}
            vals = rng.randrange(1<<n)
            paths.append((p,q,vals))
        paths.append((A,Q,rng.randrange(1<<n)))
        groups = defaultdict(list)
        for p,q,x in paths:
            check(len(p & Q)<=2 and len(q & A)<=2, "bounded crossing")
            record = tuple(tuple((i,(x>>i)&1) for i in sorted(idx))
                           for idx in (M, (p & B)-M, q & A))
            groups[record].append((p,q,x))
        for paths in groups.values():
            for (p,_,x),(_,q,y) in product(paths,repeat=2):
                check(all(((x^y)>>i)&1 == 0 for i in (p&B)|(q&A)), "record agreement")
                z = sum(((x if i in A else y) & (1<<i)) for i in domain)
                check(not any(((x^z)>>i)&1 for i in p), "prefix")
                check(not any(((y^z)>>i)&1 for i in q), "suffix")
                tests += 1
    print(f"Adaptive paths: {tests} agreement checks with anchor and two overlap lists")


if __name__ == "__main__":
    schedule_checks()
    layout_check(affine_checks())
    anchor_check()
    print("All schedule checks passed.")
