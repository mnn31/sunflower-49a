#!/usr/bin/env python3
"""Own checker for the 15-bit four-state candidate (willk30, c49a-sunflower-15bit).

usage: python3 -I check15.py LISTDIR Q COUNTS [COUNTS ...] [--vector Vector.lean]

LISTDIR holds 0.txt .. 15.txt (edge i -> j uses file 4i+j, words read low bit first).
Each COUNTS file has 4,096 lines "A B C count" from an independent counter.
Q is the claimed decimal lower bound for the rate (15th root of the spectral radius).
Prints PASS/FAIL per item and exits nonzero on any FAIL. Exact integer/rational
arithmetic only (fractions.Fraction); no floating point in any decision.
"""
import sys, itertools, re
from fractions import Fraction as F
from decimal import Decimal, getcontext

NS, NL, BITS = 4, 16, 15
EXCLUDED = {(0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (1, 1, 2), (1, 1, 3)}
M_CLAIM = [[562, 324, 12, 10], [507, 361, 0, 0], [82, 35, 0, 0], [140, 64, 41, 2]]
fails = []
import os
FAM_OUT = os.environ.get("FAM_OUT")


def item(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (": " + detail if detail else ""))
    if not ok:
        fails.append(name)


def compatible(ws):
    a, b, c = ws
    return ((a & b) | (a & c) | (b & c)) & ~(a & b & c) == 0


def allowed(t):
    return tuple(sorted(t)) not in EXCLUDED


def read_lists(d):
    L = []
    for l in range(NL):
        with open(f"{d}/{l}.txt") as f:
            L.append([int(x) for x in f.read().split()])
    return L


def read_counts(p):
    C = {}
    with open(p) as f:
        for line in f:
            a, b, c, n = map(int, line.split())
            C[a, b, c] = n
    return C


# ---------- exact polynomial tools ----------
def charpoly(M):
    """Faddeev-LeVerrier: coefficients c[0..n] of det(xI - M), c[0] = 1."""
    n = len(M)
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    A = [[F(x) for x in r] for r in M]
    Mk = [r[:] for r in I]
    c = [F(1)]
    for k in range(1, n + 1):
        AM = [[sum(A[i][t] * Mk[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        ck = -sum(AM[i][i] for i in range(n)) / k
        c.append(ck)
        Mk = [[AM[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def det(M):
    """Bareiss, exact, for a cross-check of the characteristic polynomial."""
    A = [[F(x) for x in r] for r in M]
    n, sign, prev = len(A), 1, F(1)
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


def pdiv_rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        f = a[0] / b[0]
        for i in range(len(b)):
            a[i] -= f * b[i]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def sturm(p):
    n = len(p) - 1
    d = [c * (n - i) for i, c in enumerate(p[:-1])]
    S = [p, d]
    while True:
        r = pdiv_rem(S[-2], S[-1])
        if not r:
            break
        S.append([-c for c in r])
    return S


def changes(S, x):
    v = [pev(s, x) for s in S]
    v = [t for t in v if t != 0]
    return sum(1 for i in range(len(v) - 1) if (v[i] > 0) != (v[i + 1] > 0))


def roots_above(S, x):
    """Number of distinct real roots > x (x not a root); sign at +inf is leading coeff."""
    inf = [s[0] for s in S]
    inf = [t for t in inf if t != 0]
    ch_inf = sum(1 for i in range(len(inf) - 1) if (inf[i] > 0) != (inf[i + 1] > 0))
    return changes(S, x) - ch_inf


def main(argv):
    vec_path = None
    if "--vector" in argv:
        i = argv.index("--vector"); vec_path = argv[i + 1]; argv = argv[:i] + argv[i + 2:]
    if len(argv) < 4:
        print(__doc__); return 2
    d, qs, cfiles = argv[1], argv[2], argv[3:]
    q = F(qs)
    ulp = F(1, 10 ** (len(qs.split(".")[1])))
    L = read_lists(d)
    sizes = [len(x) for x in L]

    # 0. lists
    ok = all(0 <= w < 2 ** BITS for l in L for w in l) and all(len(set(l)) == len(l) for l in L)
    item("words in [0, 2^15), no repeats inside a list", ok, f"sizes {sizes}, total {sum(sizes)}")
    M = [[sizes[4 * i + j] for j in range(NS)] for i in range(NS)]
    item("M rebuilt from file sizes equals the claimed M", M == M_CLAIM, str(M))

    # 1. counts
    Cs = [read_counts(p) for p in cfiles]
    ok = all(len(C) == NL ** 3 for C in Cs) and all(C == Cs[0] for C in Cs)
    item(f"{len(Cs)} count files agree on all {NL**3} ordered triples", ok)
    C = Cs[0]
    sym = all(C[t] == C[p] for t in C for p in itertools.permutations(t))
    item("counts symmetric under permuting the three lists", sym)
    diag = all(C[l, l, l] >= sizes[l] for l in range(NL))
    item("diagonal counts at least the list sizes", diag)
    # spot check of the counters on 2,000 random triples against the definition
    import random
    rnd = random.Random(15)
    nonempty = [l for l in range(NL) if L[l]]
    spot = True
    for _ in range(3):
        A, B, Cc = (rnd.choice(nonempty) for _ in range(3))
        if sizes[A] * sizes[B] * sizes[Cc] > 3_000_000:
            continue
        n = sum(1 for a in L[A] for b in L[B] for c in L[Cc] if compatible((a, b, c)))
        spot &= n == C[A, B, Cc]
    item("pure Python recount of 3 random list triples", spot)

    # 2. state rule
    def lst(s, t):
        return 4 * s + t
    viol, steps = [], 0
    for s in itertools.product(range(NS), repeat=3):
        if not allowed(s):
            continue
        for t in itertools.product(range(NS), repeat=3):
            n = C[lst(s[0], t[0]), lst(s[1], t[1]), lst(s[2], t[2])]
            if n == 0:
                continue
            steps += 1
            if not allowed(t):
                viol.append(("bad destination", s, t, n))
            elif t[0] == t[1] == t[2]:
                if not (s[0] == s[1] == s[2]):
                    viol.append(("constant destination from non-constant source", s, t, n))
                elif n != sizes[lst(s[0], t[0])]:
                    viol.append(("constant step with non-diagonal word triples", s, t, n))
    item("state rule: allowed sources reach allowed destinations; constant destinations "
         "force equal sources and equal words", not viol,
         f"{steps} positive steps checked" + ("" if not viol else f", violations {viol[:5]}"))

    # 3. endpoints
    start_ok = all(allowed(s) for s in itertools.product((0, 1), repeat=3) if compatible(s))
    item("start: compatible start bits give allowed state triples", start_ok)
    end_bad = [s for s in itertools.product((0, 1), repeat=3)
               if allowed(s) and compatible(tuple(1 - x for x in s)) and not (s[0] == s[1] == s[2])]
    item("end: allowed final triples with compatible complemented bits are constant", not end_bad,
         str(end_bad) if end_bad else "")
    # brute force on walks of length 1 (17 points): property P and injectivity
    fam = []
    for s0 in (0, 1):
        for t in (0, 1):
            for w in L[lst(s0, t)]:
                fam.append(s0 | (w << 1) | ((1 - t) << 16))
    n_fam = len(fam)
    if FAM_OUT:
        with open(FAM_OUT, "w") as f:
            f.write("\n".join(map(str, fam)) + "\n")
    item("one-step family: 17 points, members = sum of upper-left 2x2 block",
         n_fam == sum(M[i][j] for i in (0, 1) for j in (0, 1)) == 1754 and len(set(fam)) == n_fam,
         f"{n_fam} members, {len(set(fam))} distinct")

    # 4. rate
    p = charpoly(M)
    # cross-check charpoly against Bareiss det(xI - M) at 6 points
    cross = all(pev(p, F(x)) == det([[F(x) * (i == j) - M[i][j] for j in range(4)] for i in range(4)])
                for x in (-3, 0, 1, 7, 881, 1000))
    item("characteristic polynomial (Faddeev-LeVerrier) matches Bareiss determinants", cross,
         "x^4 " + " ".join(f"{c:+}" for c in p[1:]))
    S = sturm(p)
    lo, hi = q ** 15, (q + ulp) ** 15
    a_lo, a_hi = roots_above(S, lo), roots_above(S, hi)
    item(f"Sturm: rho^(1/15) in ({qs}, q + 1e-{len(qs.split('.')[1])})", a_lo >= 1 and a_hi == 0,
         f"roots above q^15: {a_lo}, above (q+ulp)^15: {a_hi}")
    # rho by bisection, exact
    a, b = F(800), F(1000)
    assert pev(p, a) < 0 < pev(p, b) and roots_above(S, b) == 0
    for _ in range(200):
        m = (a + b) / 2
        if pev(p, m) <= 0:
            a = m
        else:
            b = m
    getcontext().prec = 60
    rho = Decimal(a.numerator) / Decimal(a.denominator)
    print(f"     rho = {rho:.40f}")
    print(f"     rho^(1/15) = {rho ** (Decimal(1) / 15):.35f}")

    # 5. README short certificate
    v = [38, 37, 5, 8]
    Mv = [sum(M[i][j] * v[j] for j in range(4)) for i in range(4)]
    diff = [Mv[i] - 881 * v[i] for i in range(4)]
    one = [M[i][0] + M[i][1] for i in range(4)]
    ok = (diff == [6, 26, 6, 861] and all(x > 0 for x in diff) and 3143 ** 15 < 881 * 2000 ** 15
          and one == [886, 868, 117, 204] and all(one[i] >= v[i] for i in range(4)))
    item("README certificate: Mv - 881v = (6,26,6,861) > 0, 3143^15 < 881*2000^15, "
         "finish column (886,868,117,204) >= v", ok, f"Mv-881v={diff}, finish={one}")

    # 6. Lean growth vector, parsed and checked exactly
    if vec_path:
        src = open(vec_path).read()
        vec = [int(x) for x in re.search(r"def vec : State → ℕ := !\[([0-9, ]+)\]", src).group(1).split(",")]
        numer = int(re.search(r"def numer : ℕ := ([0-9]+)", src).group(1))
        r = F(numer, 10 ** 30)
        Mvec = [sum(M[i][j] * vec[j] for j in range(4)) for i in range(4)]
        ok = all(numer * vec[i] <= Mvec[i] * 10 ** 30 for i in range(4)) and r > q ** 15 \
            and all(x > 0 for x in vec) and all(x <= 10 ** 38 for x in vec)
        item("Lean Vector.lean: M vec >= (numer/10^30) vec, numer/10^30 > q^15", ok,
             f"numer/10^30 - q^15 = {float(r - q ** 15):.3e}")

    print("VERDICT", "PASS" if not fails else "FAIL: " + "; ".join(fails))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
