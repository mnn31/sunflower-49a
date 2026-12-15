#!/usr/bin/env python3
"""Collatz-Wielandt certificate for the 4x4 walk matrix: integer v > 0 and rational lam with
M v >= lam v entrywise and q^24 < lam, q = 1.570595149478801. Then rho(M) >= lam > q^24.
Also checks (M u)_j >= 1 for every state j, u = (1,1,0,0), used to pass from v back to u."""
from fractions import Fraction
M = [[26497, 16048, 18, 0], [36688, 26497, 0, 0], [2635, 20, 10457, 9088], [10, 0, 29869, 26497]]
q = Fraction(1570595149478801, 10**15)
q24 = q**24
lam = Fraction(5076238807538765, 10**11)  # 50762.38807538765
assert q24 < lam, "lam too small"
v = [10**30] * 4
for _ in range(4000):
    w = [sum(M[i][j] * v[j] for j in range(4)) for i in range(4)]
    m = max(w); v = [x * 10**30 // m for x in w]
v = [x // 10**8 for x in v]                  # ~22-digit integers
Mv = [sum(M[i][j] * v[j] for j in range(4)) for i in range(4)]
ok = all(Mv[i] * 10**11 >= 5076238807538765 * v[i] for i in range(4)) and all(x > 0 for x in v)
print("v =", v)
print("M v >= lam v:", ok)
print("slack ratios:", [float(Fraction(Mv[i], v[i]) - lam) for i in range(4)])
print("q^24 < lam:", q24 < lam, " lam - q^24 =", float(lam - q24))
print("(M u)_j >= 1 for all j:", all(M[j][0] + M[j][1] >= 1 for j in range(4)))
