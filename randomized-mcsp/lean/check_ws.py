"""Independent finite checks. No assertions about higher function fields."""
def mul(x, y):
    s = 0
    while y:
        if y & 1:
            s ^= x
        y >>= 1
        x <<= 1
        if x & 512:
            x ^= 0x211
    return s

def power(x, n):
    s = 1
    for _ in range(n):
        s = mul(s, x)
    return s

def trace(x, m):
    s = 0
    for _ in range(m):
        s ^= x
        x = mul(x, x)
    return s

assert all(power(x, 511) == 1 for x in range(1, 512))
points = []
for u in range(512):
    A, B = trace(u, 5), trace(u, 4) ^ 1
    assert (A == power(B, 32)) == (trace(u, 9) == 1)
    if trace(u, 9) == 1:
        assert A and B
        points.append(u)
assert len(points) == 256
L = 511 * len(points)
a = 14*L//283
w = [4088*((32*r+510)//511) - 240*r for r in range(511)]
assert min(w) == 0 and w[16] == 4336
assert len({v % 511 for v in w}) == 511
assert sum(v//511 for v in w) == 5865 and max(w)-510 == 11266
orders = [n for v in w for n in range(v, a+1, 511)]
assert len(set(orders)) == len(orders) == 1405
assert (L, a, 9*len(orders), 45*L, L-17*a) == (130816,6471,12645,5886720,20809)
assert 45*L <= 283*(L-17*a)
for m in range(6):
    cut = 210*16**(m+1)//283
    # For m>=1 every point in this cut is below the next conductor.
    if m:
        assert cut < 16**(m+1)-16**((m+2)//2)
    assert cut//(16**m) == 11
print("WS finite checks passed. 256 trace roots, 1405 explicit orders, 12645 bits.")
