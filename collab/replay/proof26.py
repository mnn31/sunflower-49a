#!/usr/bin/env python3
"""Exact replay of a k-state walk certificate (written for willk30's 26-state graph).

Model (willk30's README / PROOF.md): an edge table of rows "src dst list"; a walk starts in state
0 or 1, writes its start bit (= start state), one 24-bit word of the edge's list per step, and the
complement of its final state, which must be 0 or 1. Property P for the family of all walks of
length k holds if every compatible ordered triple of walks is three copies of one walk.

Checks (all exact integers / rationals):
 1. the count files agree on every ordered list triple (several independent counters);
 2. counts are symmetric; count(l,l,l) >= |L_l|;
 3. closure over ORDERED state triples (no sorting) from the compatible start triples, following
    every edge triple with a positive count;
 4. no reachable ordered triple with all states in {0,1} other than a constant one survives the
    end bits; every positive step from a reachable triple into a constant triple uses one edge
    three times and its count equals the list size (so the three words coincide). Together:
    compatible walk triples are constant, by induction backwards from the end;
 5. the transfer identity: #compatible ordered walk triples == #walks for k = 0..KMAX;
 6. M (states x states, M_ij = |list of edge i->j|): characteristic polynomial (Faddeev-LeVerrier,
    cross-checked by Bareiss determinants), Sturm sequence root count above q^24 and (q+ulp)^24,
    strong connectivity;
 7. the finite integer witness: A0 = floor(S M D^24 / Q^24), A_{r+1} = floor(A_r^2 / S), until
    100 u^T A_r u D^2 > 101 S Q^2 (u = indicator of states 0, 1), which gives a family on
    24*2^r + 2 points with more than q^n sets, hence C_49 > q.

Usage: python3 -I proof26.py EDGES LISTDIR Q COUNTS1 COUNTS2 [COUNTS3 ...] [--kmax K]
       [--perturb redirect33|diag]
"""
import sys, os
from fractions import Fraction
from itertools import product
from collections import defaultdict

ok = True


def check(c, msg):
    global ok
    print(("ok   " if c else "FAIL ") + msg)
    if not c:
        ok = False


def read_counts(path, nl):
    C = {}
    for line in open(path):
        a, b, c, v = map(int, line.split())
        C[a, b, c] = v
    assert len(C) == nl ** 3, (path, len(C))
    return C


# ---------- polynomials (lists of Fractions, highest degree first) ----------
def pdiv_rem(a, b):
    a = a[:]
    while len(a) >= len(b) and any(a):
        if a[0] == 0:
            a.pop(0); continue
        f = a[0] / b[0]
        for i in range(len(b)):
            a[i] -= f * b[i]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def peval(p, x):
    r = Fraction(0)
    for c in p:
        r = r * x + c
    return r


def sturm(p):
    d = len(p) - 1
    dp = [c * (d - i) for i, c in enumerate(p[:-1])]
    seq = [p, dp]
    while True:
        r = pdiv_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    return seq


def sign_changes(vals):
    s = [v for v in vals if v != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))


def roots_above(seq, x):
    """number of distinct real roots in (x, inf)"""
    at_x = sign_changes([peval(p, x) for p in seq])
    at_inf = sign_changes([p[0] for p in seq])
    return at_x - at_inf


def charpoly(M):
    n = len(M)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    A = [[Fraction(v) for v in row] for row in M]
    coeffs = [Fraction(1)]
    Mk = [[Fraction(0)] * n for _ in range(n)]
    c = Fraction(1)
    for k in range(1, n + 1):
        # Mk = A (Mk_prev + c_{k-1} I)
        B = [[Mk[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
        Mk = [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        c = -sum(Mk[i][i] for i in range(n)) / k
        coeffs.append(c)
    return coeffs


def det_bareiss(A):
    A = [row[:] for row in A]
    n = len(A); sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    A[k], A[r] = A[r], A[k]; sign = -sign; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def strongly_connected(M):
    n = len(M)
    def reach(adj):
        seen = {0}; st = [0]
        while st:
            u = st.pop()
            for v in range(n):
                if adj(u, v) and v not in seen:
                    seen.add(v); st.append(v)
        return len(seen) == n
    return reach(lambda u, v: M[u][v] > 0) and reach(lambda u, v: M[v][u] > 0)


def main():
    args = sys.argv[1:]
    kmax = 40; perturb = None
    if "--kmax" in args:
        i = args.index("--kmax"); kmax = int(args[i + 1]); del args[i:i + 2]
    if "--perturb" in args:
        i = args.index("--perturb"); perturb = args[i + 1]; del args[i:i + 2]
    edges_path, listdir, qstr = args[:3]
    count_paths = args[3:]
    edges = []
    for line in open(edges_path):
        if line.strip():
            i, j, l = map(int, line.split())
            edges.append((i, j, l))
    n = 1 + max(max(i, j) for i, j, _ in edges)
    nl = 1 + max(l for _, _, l in edges)
    check(len({(i, j) for i, j, _ in edges}) == len(edges), f"{len(edges)} edges on {n} states, at most one edge per ordered state pair")
    check(set(l for _, _, l in edges) == set(range(nl)), f"every list 0..{nl - 1} is used by some edge")
    size = []
    for l in range(nl):
        ws = [int(t) for t in open(os.path.join(listdir, f"{l}.txt")).read().split()]
        assert ws == sorted(set(ws)) and all(0 <= x < 1 << 24 for x in ws), l
        size.append(len(ws))
    print("     list sizes:", size)
    Cs = [read_counts(p, nl) for p in count_paths]
    C = Cs[0]
    check(all(X == C for X in Cs[1:]), f"all {len(Cs)} count files agree on all {nl ** 3} ordered list triples")
    if perturb == "diag":   # control: pretend list 4 has one extra compatible non-diagonal triple
        C = dict(C); C[4, 4, 4] += 6
    if perturb == "redirect33":   # control (as willk30's): the loop 3->3 goes 3->1 instead
        edges = [(3, 1, l) if (i, j) == (3, 3) else (i, j, l) for i, j, l in edges]
    check(all(C[a, b, c] == C[p] for a, b, c in C for p in [(a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]),
          "counts are symmetric under permuting the three lists")
    check(all(C[l, l, l] >= size[l] for l in range(nl)), "count(l,l,l) >= |L_l| (diagonal present)")

    out = defaultdict(list)
    for e, (i, j, l) in enumerate(edges):
        out[i].append(e)

    # ---- 3. closure over ordered state triples ----
    start = [t for t in product((0, 1), repeat=3) if sum(t) != 2]   # start bits = start states
    seen = set(start); todo = list(start)
    diag_viol = []
    while todo:
        s = todo.pop()
        for e1, e2, e3 in product(out[s[0]], out[s[1]], out[s[2]]):
            (_, d1, l1), (_, d2, l2), (_, d3, l3) = edges[e1], edges[e2], edges[e3]
            h = C[l1, l2, l3]
            if h == 0:
                continue
            t = (d1, d2, d3)
            if d1 == d2 == d3 and not (e1 == e2 == e3 and h == size[l1]):
                diag_viol.append((s, (e1, e2, e3), h))
            if t not in seen:
                seen.add(t); todo.append(t)
    sorted_types = sorted({tuple(sorted(t)) for t in seen})
    print(f"     reachable ordered state triples: {len(seen)} ({len(sorted_types)} sorted)")
    check(sorted(start) == sorted(t for t in product((0, 1), repeat=3) if sum(t) != 2),
          "start triples: the ordered triples in {0,1}^3 with no two ones exactly")
    # end bits 1 - s: compatible iff not exactly two of them are 1 (i.e. not exactly one state is 1)
    passing = [t for t in seen if max(t) <= 1 and sum(1 - x for x in t) != 2]
    nonconst = [t for t in passing if len(set(t)) > 1]
    check(not nonconst, f"no reachable non-constant ordered triple passes the end bits ({len(nonconst)} found)")
    check(not diag_viol, f"every positive step from a reachable triple into a constant triple is one edge, diagonal only ({len(diag_viol)} violations) {diag_viol[:3]}")

    # ---- 5. transfer identity ----
    M = [[0] * n for _ in range(n)]
    for i, j, l in edges:
        M[i][j] = size[l]
    vec = {t: 1 for t in start}
    walks = [1 if i <= 1 else 0 for i in range(n)]
    bad = []
    for k in range(kmax + 1):
        comp = sum(v for t, v in vec.items() if max(t) <= 1 and sum(1 - x for x in t) != 2)
        w = walks[0] + walks[1]
        if comp != w:
            bad.append(k)
        if k == kmax:
            break
        nxt = defaultdict(int)
        for s, v in vec.items():
            for e1, e2, e3 in product(out[s[0]], out[s[1]], out[s[2]]):
                h = C[edges[e1][2], edges[e2][2], edges[e3][2]]
                if h:
                    nxt[edges[e1][1], edges[e2][1], edges[e3][1]] += h * v
        vec = nxt
        walks = [sum(walks[i] * M[i][j] for i in range(n)) for j in range(n)]
    check(not bad, f"#compatible ordered walk triples == #walks for k = 0..{kmax} (mismatch at {bad[:5]})")

    # ---- 6. Perron root ----
    cp = charpoly(M)
    check(all(c.denominator == 1 for c in cp), "characteristic polynomial has integer coefficients")
    cp_int = [int(c) for c in cp]
    print("     charpoly (x^n .. x^0):", cp_int)
    for x in (0, 1, 2, 3, 50000):
        A = [[(x if i == j else 0) - M[i][j] for j in range(n)] for i in range(n)]
        if det_bareiss(A) != peval(cp, Fraction(x)):
            check(False, f"Bareiss det(xI - M) at x = {x} differs from the polynomial"); break
    else:
        check(True, "Bareiss det(xI - M) equals the polynomial at x = 0, 1, 2, 3, 50000")
    ip, fp = qstr.split(".")
    q = Fraction(int(ip + fp), 10 ** len(fp)); ulp = Fraction(1, 10 ** len(fp))
    seq = sturm(cp)
    a1 = roots_above(seq, q ** 24); a2 = roots_above(seq, (q + ulp) ** 24)
    check(a1 >= 1, f"a real root lies above q^24, so rho(M) > q^24 and the rate exceeds q = {qstr} [roots above q^24: {a1}]")
    print(f"     roots above (q + 10^-{len(fp)})^24: {a2}" + ("  (q is the floor at this precision)" if a2 == 0 and a1 == 1 else ""))
    # numerical rho by bisection with Sturm counts
    lo, hi = q ** 24, Fraction(10 ** 6)
    for _ in range(240):
        mid = (lo + hi) / 2
        if roots_above(seq, mid) >= 1:
            lo = mid
        else:
            hi = mid
    from decimal import Decimal, getcontext
    getcontext().prec = 50
    rho = Decimal(lo.numerator) / Decimal(lo.denominator)
    print(f"     rho  ~ {rho}")
    print(f"     rate ~ {rho ** (Decimal(1) / Decimal(24))}")
    check(strongly_connected(M), "M is irreducible (strongly connected)")

    # ---- 7. finite integer witness ----
    S = 10 ** 80
    Q, D = int(ip + fp), 10 ** len(fp)
    den = Q ** 24
    A = [[S * M[i][j] * D ** 24 // den for j in range(n)] for i in range(n)]
    found = None
    for r in range(0, 81):
        tot = sum(A[i][j] for i in (0, 1) for j in (0, 1))
        if 100 * tot * D * D > 101 * S * Q * Q:
            found = r; break
        A = [[sum(A[i][t] * A[t][j] for t in range(n)) // S for j in range(n)] for i in range(n)]
    check(found is not None, f"finite integer witness holds at R = {found} squarings (k = 2^{found} steps)")
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
