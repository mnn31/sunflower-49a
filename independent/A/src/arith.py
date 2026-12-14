"""Exact integer arithmetic for parts 4 and 5 (no floats in any decisive comparison)."""
from math import isqrt
from fractions import Fraction as F

N00, N01, N10, N11 = 16046, 26499, 26499, 36686
a, b, c = N01, N00, N11
D = b * c
print('16046*36686 =', D, '== 588663556:', D == 588663556)
r = isqrt(D)
print('isqrt(D) =', r, ' r^2 == D:', r * r == D, ' (not a perfect square => sqrt(D) irrational => rho irrational)')

# rho = a + sqrt(D). For rational x>0: x^24 < rho  <=>  y := x^24 - a satisfies (y < 0) or (y^2 < D).
def lt_rho(x):  # x^24 < rho ?
    y = x ** 24 - a
    return y < 0 or y * y < D

def gt_rho(x):  # x^24 > rho ?
    y = x ** 24 - a
    return y > 0 and y * y > D

q = F(1570593862443117, 10 ** 15)
print('q^24 < rho:', lt_rho(q))
fl = F(1570593862443117674478077484623, 10 ** 30)
eps = F(1, 10 ** 30)
print('floor30^24 < rho (lower digit bound):', lt_rho(fl))
print('(floor30+1e-30)^24 > rho (upper digit bound):', gt_rho(fl + eps))
# Perron root check: M = [[a,b],[c,a]], char poly x^2 - 2a x + a^2 - bc; roots a +- sqrt(bc)
print('M = N J =', [[N01, N00], [N11, N10]])

# Part 4 finite certificate, replayed exactly as stated
S = 10 ** 80
Q = 1570593862443117
M = [[N01, N00], [N11, N10]]
den = Q ** 24
A = [[(S * M[i][j] * 10 ** (15 * 24)) // den for j in range(2)] for i in range(2)]  # floor(S*M/q^24)
for _ in range(44):
    A = [[sum(A[i][t] * A[t][j] for t in range(2)) // S for j in range(2)] for i in range(2)]
tot = sum(A[i][j] for i in range(2) for j in range(2))
lhs = 100 * tot * 10 ** 30      # 100*sum(A_44), scaled by 10^30 to clear q^2 = Q^2/10^30
rhs = 101 * S * Q * Q
print('certificate 100*sum(A44) > 101*S*q^2 :', lhs > rhs)
print('  sum(A44)/S ~', str(F(tot, S).numerator * 10 ** 6 // F(tot, S).denominator), 'e-6 ; q^2*1.01 ~', str(101 * Q * Q // 10 ** 26), 'e-6')
# margin information: largest factor
print('  ratio 100*sum/(S*q^2) >= ', (100 * tot * 10 ** 30 * 10 ** 6) // (S * Q * Q), 'e-6 (in units of 1/100)')
k = 2 ** 44
n = 24 * k + 2
print('k = 2^44 =', k, ' n = 24k+2 =', n, ' == 422212465065986:', n == 422212465065986)

# Part 5 comparison
rec = F(1570435863839853, 10 ** 15)
print('claimed q > record:', q > rec, ' difference q - record =', q - rec, '=', float(q - rec))
# also exact rate vs record: record rate's own radical
print('rho_new^(1/24) > record since q^24 < rho and q > record:', lt_rho(q) and q > rec)
# Old block's rate for reference (exact comparison of the two radicals not needed)
def lt_rho_gen(x, a_, D_):
    y = x ** 24 - a_
    return y < 0 or y * y < D_
print('record rate (26421+sqrt(586510340))^(1/24) < q (i.e. q^24 > old rho):', not lt_rho_gen(q, 26421, 16010 * 36634))
