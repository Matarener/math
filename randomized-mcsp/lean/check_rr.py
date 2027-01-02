"""Independent arithmetic checks for Section 8. Python 3.9+, no packages."""
if not __debug__:
    raise SystemExit("Run without -O")

def degree_bound(length):
    # Tightest n and genus compatible with the selection rule at this length.
    n = length // 34000
    genus = 37 * (length + 1) // 748
    a = 14 * length // 283
    d = length - 17 * a
    assert d > 0 and genus <= a
    assert n <= 9 * (a + 1 - genus)
    assert 45 * length <= 283 * d

for length in range(34000, 1034000):
    degree_bound(length)
for k in (10, 1000, 1000000, 10**60):
    for w in (283, 748, 34000, 283 * 748 * 34000):
        for offset in (-1, 0, 1):
            length = k * w + offset
            if length >= 34000:
                degree_bound(length)

# At limiting point/genus ratio, 282 is too small for this certificate.
for k in (1, 100, 10000):
    length, genus = 465*k - 1, 23*k
    assert 45*length > 282*(length-17*genus)
# The old slope can fail for 283. The stronger tail bound is used.
length, genus = 101*10000 - 1, 5*10000
assert 14*length // 283 < genus
assert 748*genus > 37*(length+1)
assert (45*512, 9*17, 512-17*16) == (23040, 153, 240)
assert 45*512 == 96*240 and 48*240 == 11520
print("RR arithmetic passed for 1000000 consecutive lengths, large edges and limiting ratios.")
