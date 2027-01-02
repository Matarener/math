"""Finite controls for the adaptive rank argument, standard Python only."""
from itertools import product
from random import Random

def affine_rank(trace):
    # The low bit is the value at the zero input. Eliminate constants first.
    rows = {}
    for f in trace:
        v = sum((a ^ f[0]) << i for i,a in enumerate(f))
        while v:
            j = v.bit_length()-1
            if j not in rows:
                rows[j] = v
                break
            v ^= rows[j]
    return len(rows)

def replay(trace):
    labels = [()] * len(trace[0])
    chosen = []
    for j,f in enumerate(trace):
        if len(set(zip(labels,f))) > len(set(labels)):
            chosen.append(j)
            labels = [z+(b,) for z,b in zip(labels,f)]
    columns = list(zip(*trace))
    assert len(set(columns)) == len(set(labels))
    classes = {tuple(a^f[0] for a in f) for f in trace}
    classes.discard((0,) * len(labels))
    rank = affine_rank(trace)
    assert len(chosen) <= rank <= len(classes) <= (1 << rank)-1
    return len(chosen),rank,len(classes)

def main():
    fs = list(product((0,1), repeat=4))
    cases = 0
    for trace in product(fs,repeat=3):
        replay(trace)
        cases += 1
    xs = list(product((0,1),repeat=5))
    ins = list(zip(*xs))
    rng = Random(1093)
    for _ in range(1000):
        regs = list(ins)
        trace = []
        for i in range(35):
            f = rng.choice(fs)
            a,b = rng.choices(regs,k=2)
            c = tuple(f[2*x+y] for x,y in zip(a,b))
            regs[rng.randrange(len(regs))] = c
            if rng.randrange(3):
                trace.append(c)
        replay(trace)
    all_parities = [tuple(sum(a*b for a,b in zip(mask,x))%2 for x in xs)
                    for mask in xs if any(mask)]
    assert replay(all_parities)==(5,5,31)
    assert replay([ins[0],ins[1],tuple(a & b for a,b in zip(*ins[:2]))])==(2,3,3)
    for W in range(1,9):
        for M in range(40):
            k = W*M+1
            e = (W-1)*M
            w = max(k,(1209*k+298336*e+99731)//99732)
            for z in range(M+2):
                a = min(k,z+e)
                assert 299545*a <= 99732*w + 298336*z
    print('rank controls passed:',cases,'exhaustive traces and 1000 adaptive networks')
    print('all nonzero 5-bit parities (innovations, rank, classes):',replay(all_parities))

if __name__=='__main__':
    main()
