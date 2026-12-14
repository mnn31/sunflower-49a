"""Integer-only arithmetic checks for the 49a claim (parts 3 and 4)."""
from math import isqrt
N00, N01, N10, N11 = 16046, 26499, 26499, 36686
D = N00 * N11
assert D == 588663556, D
assert isqrt(D) ** 2 != D            # rho irrational
a = N01                              # = N10, so rho = a + sqrt(D) exactly
# characteristic polynomial of M=[[a,N00],[N11,a]]: x^2 - 2a x + (a^2 - D); rho = a + sqrt(D)

def below_rho(num, den_exp):
    """True iff (num/10^den_exp)^24 < a + sqrt(D)  (exact, integers only)."""
    X = num ** 24 - a * 10 ** (24 * den_exp)       # 10^(24e) * (x^24 - a)
    return X < 0 or X * X < D * 10 ** (48 * den_exp)

def above_rho(num, den_exp):
    X = num ** 24 - a * 10 ** (24 * den_exp)
    return X > 0 and X * X > D * 10 ** (48 * den_exp)

q = 1570593862443117; qe = 15
print("q^24 < 26499+sqrt(D):", below_rho(q, qe))
L = 1570593862443117674478077484623; Le = 30
print("30-digit floor: L^24 < rho:", below_rho(L, Le), " (L+1)^24 > rho:", above_rho(L + 1, Le))
# 31st..40th digits for information
lo = 0
for e in range(31, 41):
    pass
# compute floor(rho^(1/24) * 10^40) by bisection, integers only
lo, hi = 1 * 10**40, 2 * 10**40
while hi - lo > 1:
    mid = (lo + hi) // 2
    if below_rho(mid, 40): lo = mid
    else: hi = mid
print("floor(rate*10^40) =", lo)

# Part 4 certificate replay, exactly as stated
S = 10 ** 80
M = [[26499, 16046], [36686, 26499]]
q24 = q ** 24; s24 = 10 ** (qe * 24)
A = [[(S * M[i][j] * s24) // q24 for j in range(2)] for i in range(2)]   # floor(S*M/q^24)
for _ in range(44):
    A = [[(sum(A[i][t] * A[t][j] for t in range(2))) // S for j in range(2)] for i in range(2)]
tot = sum(map(sum, A))
lhs = 100 * tot * 10 ** (2 * qe)
rhs = 101 * S * q * q
print("A_44 =", A)
print("100*sum(A_44) > 101*S*q^2 :", lhs > rhs, " ratio sum/(S q^2) ~", (tot * 10**(2*qe) * 10**6) // (S*q*q) / 1e6)
# Sanity of logic: compare 1^T M^K 1 > q^n where K=2^44, via logs (float, info only)
import math
rho = a + math.sqrt(D)
print("float rate", rho ** (1/24))
# earlier rows reproduced from port-count formula rho = (N10+N01)/2 + sqrt(((N10-N01)/2)^2 + N00 N11)
def rate(N00, N01, N10, N11, step):
    r = (N10 + N01) / 2 + math.sqrt(((N10 - N01) / 2) ** 2 + N00 * N11)
    return r, r ** (1 / step)
print("Cla2026 K5 (11,20,20,24), 8 pts/copy:", rate(11, 20, 20, 24, 8), " (20+2sqrt66)^(1/8) =", (20 + 2*math.sqrt(66)) ** (1/8))
print("FultzC492026 (16010,26421,26421,36634):", rate(16010, 26421, 26421, 36634, 24), " page value 1.570435863839853")
print("DuC492026 (16008,26417,26417,36634):", rate(16008, 26417, 26417, 36634, 24), " page >1.570428740017865")
print("IRSI v1.1 rows (1802,1360),(1080,1908) 18 pts:", ((1802+1908)/2 + math.sqrt(((1802-1908)/2)**2 + 1360*1080)) ** (1/18))
print("Kos2026 (33969,64728,64728,88867) 26 pts:", rate(33969, 64728, 64728, 88867, 26))
