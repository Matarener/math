"""Numeric check of the key layer inequality (Lemma 3.8 of the paper).

For alpha = 4/(3(lambda+2)), h = floor(alpha*l) - 1, u = n - c*l (worst case of the layered
construction), t = floor((u-h)/(3h)), g = 4t+4, J = n^4, the light/middle-weight bound needs
    (n - log2(2 q v^(1/g) J)) * g  >=  (lambda+2) * n^2 / l + n.
We print lhs/rhs (> 1 means the inequality holds with exact rounding of h and t).
"""
from math import log2, floor

def ratio(log2n, lam, c=10):
    n = 2 ** log2n
    l = log2n
    alpha = 4 / (3 * (lam + 2))
    h = floor(alpha * l) - 1
    if h < 1:
        return None, alpha
    u = n - c * l
    t = floor((u - h) / (3 * h))
    g = 4 * t + 4
    logv = u + 1 - h
    per_edge = u - (1 + h + logv / g + 4 * l)      # -log2(2 q v^(1/g) J / M)
    return per_edge * g / ((lam + 2) * n * n / l + n), alpha

for lam in (128, 8, 1, 0.1, 0.01):
    for log2n in (20, 40, 80, 200, 400):
        r, a = ratio(log2n, lam)
        msg = "h < 1: asymptotic regime not reached" if r is None else f"lhs/rhs = {r:.4f}"
        print(f"lambda={lam:<6} alpha={a:.4f} log2(n)={log2n:<4} {msg}")
