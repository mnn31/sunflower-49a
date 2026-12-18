#!/usr/bin/env python3
"""Exact rate certificate for a 15-bit walk automaton (own code; same conditions as the
Du / Wright Lean development).

usage: python3 -I cert49.py AUT DIGITS [OUT.json]       find, check and write a certificate
       python3 -I cert49.py AUT --check CERT.json        check a certificate only

Conditions, integers only (M recomputed from the word lists, M_ia = number of words on i -> a):
  (1) P v_i <= Q (M v)_i for all i, v_i > 0          => rho(M) >= P/Q
  (2) v_i <= D (M^K0 f)_i for all i, f = indicator of states {0,1}  (start-up cover)
  (3) num^15 Q < P den^15                            => num/den < (P/Q)^(1/15) <= rho^(1/15)
Also: exact Sturm count of the characteristic polynomial (Faddeev-LeVerrier, checked against
Bareiss determinants) giving num/den < rho^(1/15) < (num+1)/den when that holds.
"""
import sys, json
from fractions import Fraction as F
import numpy as np


def read(path):
    tok = open(path).read().split(); p = 0
    n = int(tok[p]); p += 1; nt = int(tok[p]); p += 1 + 3 * nt
    ne = int(tok[p]); p += 1
    M = [[0] * n for _ in range(n)]
    for _ in range(ne):
        i, a, c = int(tok[p]), int(tok[p + 1]), int(tok[p + 2]); p += 3
        w = tok[p:p + c]; p += c
        assert len(set(w)) == c, "repeated word"
        assert M[i][a] == 0, "repeated edge"
        M[i][a] = c
    assert p == len(tok), "trailing data"
    return n, M


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def charpoly(M):
    n = len(M); A = [[F(x) for x in r] for r in M]
    Mk = [[F(int(i == j)) for j in range(n)] for i in range(n)]; c = [F(1)]
    for k in range(1, n + 1):
        AM = [[sum(A[i][t] * Mk[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        ck = -sum(AM[i][i] for i in range(n)) / k; c.append(ck)
        Mk = [[AM[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def det(M):
    A = [[F(x) for x in r] for r in M]; n = len(A); sign = 1; prev = F(1)
    for k in range(n - 1):
        if A[k][k] == 0:
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    A[k], A[r] = A[r], A[k]; sign = -sign; break
            else:
                return F(0)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def pev(p, x):
    r = F(0)
    for c in p:
        r = r * x + c
    return r


def sturm(p):
    n = len(p) - 1
    S = [p, [c * (n - i) for i, c in enumerate(p[:-1])]]
    while True:
        a, b = S[-2][:], S[-1]
        while len(a) >= len(b):
            f = a[0] / b[0]
            for i in range(len(b)):
                a[i] -= f * b[i]
            a.pop(0)
        while a and a[0] == 0:
            a.pop(0)
        if not a:
            return S
        S.append([-c for c in a])


def above(S, x):
    def ch(vals):
        v = [t for t in vals if t != 0]
        return sum(1 for i in range(len(v) - 1) if (v[i] > 0) != (v[i + 1] > 0))
    return ch([pev(s, x) for s in S]) - ch([s[0] for s in S])


def check(n, M, C):
    v, P, Q, K0, D = C["subEig"], C["P_num"], C["Q_den"], C["K0_init"], C["D_init"]
    num, den = C["bound_num"], C["bound_den"]
    ok0 = len(v) == n and all(isinstance(x, int) and x > 0 for x in v) and P > 0 and Q > 0 and D > 0
    Mv = matvec(M, v)
    ok1 = all(P * v[i] <= Q * Mv[i] for i in range(n))
    c = [1 if i < 2 else 0 for i in range(n)]
    for _ in range(K0):
        c = matvec(M, c)
    ok2 = all(v[i] <= D * c[i] for i in range(n))
    ok3 = num ** 15 * Q < P * den ** 15
    return ok0 and ok1 and ok2 and ok3, (ok0, ok1, ok2, ok3)


def sturm_interval(M, num, den):
    p = charpoly(M)
    n = len(M)
    for x in (-2, 0, 1, 5, 881, 900):
        xi = [[F(x) * (i == j) - M[i][j] for j in range(n)] for i in range(n)]
        assert pev(p, F(x)) == det(xi), "charpoly mismatch"
    S = sturm(p)
    return above(S, F(num, den) ** 15), above(S, F(num + 1, den) ** 15)


def main(a):
    n, M = read(a[1])
    if a[2] == "--check":
        C = json.load(open(a[3]))
        ok, parts = check(n, M, C)
        lo, hi = sturm_interval(M, C["bound_num"], C["bound_den"])
        print(f"sub-eigenvector, cover, rate inequality: {parts}; Sturm roots above q^15: {lo}, "
              f"above (q+1/den)^15: {hi}")
        print("CERT OK" if ok and lo >= 1 else "CERT FAIL")
        return 0 if ok and lo >= 1 else 1
    digits = int(a[2])
    A = np.array(M, dtype=float)
    w, V = np.linalg.eig(A)
    k = int(np.argmax(w.real)); x = np.abs(V[:, k].real)
    # refine by power iteration on (A + I) in float, then scale to integers
    for _ in range(2000):
        x = A @ x + x; x /= x.sum()
    Q = 10 ** 14
    v = [max(1, int(x[i] / x.max() * Q)) for i in range(n)]
    Mv = matvec(M, v)
    P = min((Q * Mv[i]) // v[i] for i in range(n))
    c = [1 if i < 2 else 0 for i in range(n)]; K0 = 0
    while not all(ci > 0 for ci in c):
        c = matvec(M, c); K0 += 1
        assert K0 < 20, "some state cannot reach the finish states"
    D = max(-(-v[i] // c[i]) for i in range(n))
    den = 10 ** digits
    lo, hi = den, 2 * den
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 15 * Q < P * den ** 15:
            lo = mid
        else:
            hi = mid
    C = dict(n=n, M=M, subEig=v, P_num=P, Q_den=Q, K0_init=K0, D_init=D, bound_num=lo,
             bound_den=den, bound=f"{lo}/{den}")
    ok, parts = check(n, M, C)
    s_lo, s_hi = sturm_interval(M, lo, den)
    print(f"bound {lo}/{den}; checks {parts}; Sturm roots above q^15: {s_lo}, above (q+1/den)^15: {s_hi}")
    if len(a) > 3:
        json.dump(C, open(a[3], "w"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
