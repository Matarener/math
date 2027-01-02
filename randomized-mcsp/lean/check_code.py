"""Independent finite audit. Python 3.9+, no packages required."""
from pathlib import Path
import json
import sys
import re

if not __debug__:
    raise SystemExit("Run without -O")
MOD = 0x211
PAIRS = [(i, j) for j in range(9) for i in range(j)]
PATH = Path(__file__).with_name("inner_ops.json")

inner = (PATH.parent / "MCSPAudit" / "CodeInner.lean").read_text(encoding="utf-8")
table = inner.split("def pairs :", 1)[1].split("theorem table_ok", 1)[0]
assert [(int(i), int(j)) for i, j in re.findall(r"\((\d+),(\d+)\)", table)] == PAIRS

def mul(a, b):
    y = 0
    while b:
        if b & 1:
            y ^= a
        a <<= 1
        if a & 512:
            a ^= MOD
        b >>= 1
    return y

# All nonzero residues are powers of x and are units.
p = 1
seen = set()
for _ in range(511):
    seen.add(p)
    p = mul(p, 2)
assert p == 1 and seen == set(range(1, 512))
sq = [mul(x, x) for x in range(512)]

def twists(x, y):
    a, b = x, y
    z = mul(x, y)
    for t in range(1, 5):
        a, b = sq[a], sq[b]
        z |= (mul(x, b) ^ mul(y, a)) << (9*t)
    return z

def phi(x):
    return x | sum((((x >> i) ^ (x >> j)) & 1) << k
                   for k, (i, j) in enumerate(PAIRS, 9))

# On two distinct basis vectors only their shared pair coordinate survives.
# On equal basis vectors the diagonal and all incident pairs survive.
columns = [twists(1 << i, 1 << i) for i in range(9)]
for i, j in PAIRS:
    w = twists(1 << i, 1 << j)
    columns.append(w)
    columns[i] ^= w
    columns[j] ^= w
rows = [sum(((v >> i) & 1) << j for j, v in enumerate(columns)) for i in range(45)]
ops = []

def xor(i, j):
    assert i != j
    rows[j] ^= rows[i]
    ops.append([i, j])

for i in range(45):
    if not rows[i] & (1 << i):
        xor(next(j for j in range(i+1, 45) if rows[j] & (1 << i)), i)
    for j in range(45):
        if j != i and rows[j] & (1 << i):
            xor(i, j)
assert rows == [1 << i for i in range(45)]
ops.reverse()
if sys.argv[1:] == ["--write"]:
    PATH.write_text(json.dumps(ops) + "\n", encoding="ascii")
assert json.loads(PATH.read_text(encoding="ascii")) == ops

source = (PATH.parent / "MCSPAudit" / "FieldOps.lean").read_text(encoding="utf-8")
body = source.split("def operations : List Op :=", 1)[1].split("theorem count_ops", 1)[0]
assert [[int(i), int(j)] for i,j in re.findall(r"\((\d+),(\d+)\)", body)] == ops

def run(z):
    for src, dst in ops:
        z ^= ((z >> src) & 1) << dst
    return z

assert all(run(1 << i) == c for i, c in enumerate(columns))
# Use linearity to accelerate the full truth-table check.
lut = [[run(x << (9*t)) for x in range(512)] for t in range(5)]
words = list(map(phi, range(512)))
for x, a in enumerate(words):
    for y, b in enumerate(words):
        z = a & b
        v = 0
        for r in lut:
            v ^= r[z & 511]
            z >>= 9
        assert v == twists(x, y), (x, y)
print("GF(512) inner map: rank 45, %d row additions, 262144 pairs checked." % len(ops))
