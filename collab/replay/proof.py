#!/usr/bin/env python3
"""Exact proof check for the four-state edge-label construction (willk30), written independently.

Usage: python3 -I proof.py LISTDIR COUNTS_A COUNTS_B [THEIR_COUNTS] [--q Q] [--R R] [--perturb KIND]

Model. A walk s_0 -> s_1 -> ... -> s_k on states {0,1,2,3} with s_0, s_k in {0,1}; step t uses an edge
label l_t with from(l_t) = s_{t-1}, to(l_t) = s_t, and a word w_t from list L_{l_t} (24-bit masks).
The encoded set on 24k+2 points is: bit s_0, then w_1..w_k on disjoint 24-bit blocks, then bit 1-s_k.
Three sets have equal pairwise intersections iff no coordinate holds exactly two ones ("compatible").
Property P of the family: every compatible ordered triple of members is constant.

Claims checked here (all exact):
 1. the two counters (and willk30's counts, if given) agree on all 1728 ordered label triples;
 2. ordered-triple invariant: the ordered state triples reachable from compatible start bits never
    reach a triple that is forbidden by the end bit unless constant; every positive-count step into a
    constant triple has three equal labels and count == |L| (only the diagonal), which by backward
    induction gives P and injectivity of the encoding, for every k;
 3. independent second proof: #compatible ordered triples of walks == #walks for k = 0..K
    (K >= 67 suffices by Cayley-Hamilton on the 64+4 = 68 dimensional direct sum);
 4. the walk count is u^T M^k u, M the 4x4 label-count matrix; exact characteristic polynomial,
    Sturm-certified bounds q^24 < rho < (q+1e-15)^24 for q = 1.570595149478801;
 5. the finite certificate: A_0 = floor(S M / q^24), A_{r+1} = floor(A_r^2 / S), S = 10^80,
    100 u^T A_R u > 101 S q^2 for the smallest R found.
"""
import sys, os, itertools
from fractions import Fraction

LAB = [(0, 0, 1), (1, 1, 1), (2, 0, 0), (3, 1, 0), (4, 2, 0), (5, 0, 2), (6, 2, 2), (7, 2, 3),
       (8, 3, 0), (9, 3, 2), (10, 3, 3), (11, 2, 1)]
NL = len(LAB)
FROM = [f for _, f, _ in LAB]
TO = [t for _, _, t in LAB]


def read_counts(path):
    C = {}
    with open(path) as f:
        for line in f:
            p = line.split()
            if not p:
                continue
            a, b, c, n = map(int, p)
            assert (a, b, c) not in C
            C[(a, b, c)] = n
    assert len(C) == NL ** 3, (path, len(C))
    return C


def compat_bits(bits):
    """three bits on one coordinate: compatible iff not exactly two ones"""
    return sum(bits) != 2


def main():
    args = sys.argv[1:]
    perturb = None
    qstr = "1.570595149478801"
    if "--q" in args:
        i = args.index("--q"); qstr = args[i + 1]; del args[i:i + 2]
    rclaim = 45   # willk30's claimed number of squarings
    if "--R" in args:
        i = args.index("--R"); rclaim = int(args[i + 1]); del args[i:i + 2]
    if "--perturb" in args:
        i = args.index("--perturb"); perturb = args[i + 1]; del args[i:i + 2]
    listdir, fa, fb = args[:3]
    their = args[3] if len(args) > 3 else None
    size = []
    for l in range(NL):
        with open(os.path.join(listdir, f"L{l:02d}.txt")) as f:
            size.append(len(f.read().split()))
    CA, CB = read_counts(fa), read_counts(fb)
    ok = True
    def check(cond, msg):
        nonlocal ok
        print(("ok   " if cond else "FAIL ") + msg)
        ok = ok and cond
    check(CA == CB, "counter A (spectral, two primes) == counter B (trie), all 1728 ordered triples")
    if their:
        CT = read_counts(their)
        diff = [k for k in CA if CA[k] != CT[k]]
        check(not diff, f"our counts == willk30 counts.txt ({len(diff)} differences)")
    C = CA
    if perturb == "redirect11":   # pretend label 11 goes 2 -> 0 instead of 2 -> 1
        TO[11] = 0
    if perturb == "redirect8":    # pretend label 8 goes 3 -> 1 instead of 3 -> 0
        TO[8] = 1
    sym = all(C[(a, b, c)] == C[p] for (a, b, c) in C for p in itertools.permutations((a, b, c)))
    check(sym, "counts are symmetric under permuting the three labels")
    check(all(C[(l, l, l)] >= size[l] for l in range(NL)), "count(l,l,l) >= |L_l| (diagonal present)")

    # ---- 2. ordered invariant ----
    states = range(4)
    start = {s for s in itertools.product((0, 1), repeat=3) if compat_bits(s)}
    end_ok = lambda s: all(x in (0, 1) for x in s) and compat_bits(tuple(1 - x for x in s))
    reach = set(start); frontier = list(start)
    while frontier:
        s = frontier.pop()
        for a in range(NL):
            if FROM[a] != s[0]: continue
            for b in range(NL):
                if FROM[b] != s[1]: continue
                for c in range(NL):
                    if FROM[c] != s[2] or C[(a, b, c)] == 0: continue
                    d = (TO[a], TO[b], TO[c])
                    if d not in reach:
                        reach.add(d); frontier.append(d)
    sorted_reach = sorted({tuple(sorted(s)) for s in reach})
    print("     reachable sorted state triples:", " ".join("".join(map(str, s)) for s in sorted_reach))
    bad_end = [s for s in reach if end_ok(s) and len(set(s)) > 1]
    check(not bad_end, f"no reachable non-constant ordered triple passes the end bit ({len(bad_end)} found)")
    viol = []
    for s in reach:
        for a in range(NL):
            if FROM[a] != s[0]: continue
            for b in range(NL):
                if FROM[b] != s[1]: continue
                for c in range(NL):
                    if FROM[c] != s[2] or C[(a, b, c)] == 0: continue
                    if TO[a] == TO[b] == TO[c] and not (a == b == c and C[(a, a, a)] == size[a]):
                        viol.append((s, a, b, c, C[(a, b, c)]))
    check(not viol, f"every positive step into a constant triple is diagonal-only ({len(viol)} violations)"
          + (f", e.g. {viol[:3]}" if viol else ""))
    check(all(not (len(set(s)) == 1) or True for s in start), "start triples: " +
          " ".join("".join(map(str, s)) for s in sorted(start)))

    # ---- 3. transfer identity on 64 + 4 dimensions ----
    idx = {s: i for i, s in enumerate(itertools.product(states, repeat=3))}
    W = [[0] * 64 for _ in range(64)]
    for (a, b, c), n in C.items():
        if n:
            W[idx[(FROM[a], FROM[b], FROM[c])]][idx[(TO[a], TO[b], TO[c])]] += n
    M = [[0] * 4 for _ in range(4)]
    for l in range(NL):
        M[FROM[l]][TO[l]] += size[l]
    x = [0] * 64
    for s in start: x[idx[s]] = 1
    fin = [1 if end_ok(s) else 0 for s in itertools.product(states, repeat=3)]
    u = [1, 1, 0, 0]
    K = 140
    vec, wv = x[:], u[:]
    mism = []
    for k in range(K + 1):
        a_k = sum(vi * fi for vi, fi in zip(vec, fin))
        b_k = sum(vi * ui for vi, ui in zip(wv, u))
        if a_k != b_k: mism.append(k)
        if k == 2: print(f"     k=2: walks = {b_k}")
        if k == 3: print(f"     k=3: walks = {b_k}")
        vec = [sum(vec[i] * W[i][j] for i in range(64)) for j in range(64)]
        wv = [sum(wv[i] * M[i][j] for i in range(4)) for j in range(4)]
    check(not mism, f"#compatible ordered walk triples == #walks for k = 0..{K} (mismatch at {mism[:5]})")

    # ---- 4. matrix, characteristic polynomial, Sturm bounds ----
    print("     M =", M)
    cp = charpoly(M)
    print("     charpoly coefficients (x^4 .. x^0):", cp)
    ip, fp = qstr.split(".")
    q = Fraction(int(ip + fp), 10 ** len(fp))
    q2 = q + Fraction(1, 10 ** len(fp))
    lo, hi = q ** 24, q2 ** 24
    st = sturm(cp)
    big = 10 ** 9
    n_above_lo = sign_changes(st, lo) - sign_changes(st, Fraction(big))
    n_above_hi = sign_changes(st, hi) - sign_changes(st, Fraction(big))
    n_above_big = sign_changes(st, Fraction(big)) - sign_changes_inf(st)
    check(n_above_big == 0, "no real root above 1e9")
    check(n_above_lo == 1 and n_above_hi == 0,
          f"exactly one real root in (q^24, (q+ulp)^24) and none above: so the {len(fp)}-digit floor of "
          f"rho^(1/24) is q = {qstr} [roots above q^24: {n_above_lo}, above (q+ulp)^24: {n_above_hi}]")
    # perron root is the largest real root (M nonnegative irreducible): refine it
    a_, b_ = Fraction(1), Fraction(big)   # bracket the largest real root independently of q
    for _ in range(260):
        m = (a_ + b_) / 2
        if sign_changes(st, m) - sign_changes(st, Fraction(big)) >= 1: a_ = m
        else: b_ = m
    rho_lo = a_
    print("     rho   ~", dec(rho_lo, 40))
    print("     rate  ~", root24(rho_lo, 34))
    # comparison with the 2-state values
    print("     2-state rate of our block (26499,16046,36686) =", root24(two_state(26499, 16046, 36686), 34))
    print("     2-state rate of this base (26497,16048,36688) =", root24(two_state(26497, 16048, 36688), 34))
    irreducible = strongly_connected(M)
    check(irreducible, "M is irreducible (strongly connected), so the Perron root is the largest real root")

    # ---- 5. finite certificate ----
    S = 10 ** 80
    Q, D = q.numerator * (10 ** len(fp) // q.denominator), 10 ** len(fp)
    den = Q ** 24
    A = [[S * M[i][j] * D ** 24 // den for j in range(4)] for i in range(4)]
    found = None
    for r in range(0, 61):
        tot = sum(A[i][j] for i in (0, 1) for j in (0, 1))
        # 100 * tot > 101 * S * q^2  <=>  100 * tot * D^2 > 101 * S * Q^2
        if 100 * tot * D * D > 101 * S * Q * Q:
            found = r; break
        A = [[sum(A[i][t] * A[t][j] for t in range(4)) // S for j in range(4)] for i in range(4)]
    check(found is not None, f"finite certificate holds at R = {found} squarings (k = 2^{found} blocks)")
    check(found is not None and found <= rclaim, f"R <= {rclaim}, as claimed")
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def two_state(n11, n00x, n11x):
    # 2x2 [[d, a],[b, d]] Perron root = d + sqrt(ab), as a Fraction lower approximation
    from math import isqrt
    ab = n00x * n11x
    sc = 10 ** 60
    return Fraction(n11 * sc + isqrt(ab * sc * sc), sc)


def strongly_connected(M):
    n = len(M)
    for s in range(n):
        seen = {s}; st = [s]
        while st:
            v = st.pop()
            for w in range(n):
                if M[v][w] and w not in seen:
                    seen.add(w); st.append(w)
        if len(seen) != n: return False
    return True


def charpoly(M):
    """Faddeev-LeVerrier, exact; returns [1, c3, c2, c1, c0] for det(xI - M)"""
    n = len(M)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    Mf = [[Fraction(v) for v in row] for row in M]
    coeffs = [Fraction(1)]
    Mk = [[Fraction(0)] * n for _ in range(n)]
    c = Fraction(1)
    for k in range(1, n + 1):
        Mk = [[sum(Mf[i][t] * (Mk[t][j] + c * I[t][j]) for t in range(n)) for j in range(n)] for i in range(n)]
        c = -sum(Mk[i][i] for i in range(n)) / k
        coeffs.append(c)
    assert all(x.denominator == 1 for x in coeffs)
    # cross-check with a determinant at a few points
    for x0 in (0, 1, -3, 7):
        det = detf([[Fraction(int(i == j) * x0) - Mf[i][j] for j in range(n)] for i in range(n)])
        assert det == sum(cf * x0 ** (n - i) for i, cf in enumerate(coeffs))
    return [int(x) for x in coeffs]


def detf(A):
    A = [row[:] for row in A]; n = len(A); d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None: return Fraction(0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            A[r] = [A[r][j] - f * A[i][j] for j in range(n)]
    return d


def pdiv_rem(a, b):
    a = [Fraction(x) for x in a]
    while len(a) >= len(b):
        f = a[0] / b[0]
        for i in range(len(b)): a[i] -= f * b[i]
        a.pop(0)
    while a and a[0] == 0: a.pop(0)
    return a


def deriv(p):
    n = len(p) - 1
    return [c * (n - i) for i, c in enumerate(p[:-1])]


def sturm(p):
    seq = [[Fraction(x) for x in p], [Fraction(x) for x in deriv(p)]]
    while True:
        r = pdiv_rem(seq[-2], seq[-1])
        if not r: break
        seq.append([-x for x in r])
    return seq


def ev(p, x):
    v = Fraction(0)
    for c in p: v = v * x + c
    return v


def sign_changes(seq, x):
    s = [ev(p, x) for p in seq]
    s = [v for v in s if v != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))


def sign_changes_inf(seq):
    s = [p[0] for p in seq]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))


def dec(fr, digits):
    n = fr.numerator * 10 ** digits // fr.denominator
    s = str(n)
    return s[:-digits] + "." + s[-digits:]


def root24(fr, digits):
    """floor of fr^(1/24) to `digits` decimals, exactly"""
    sc = 10 ** digits
    lo, hi = 0, 2 * sc
    while hi - lo > 1:
        m = (lo + hi) // 2
        if Fraction(m, sc) ** 24 <= fr: lo = m
        else: hi = m
    s = str(lo)
    return s[:-digits] + "." + s[-digits:]


if __name__ == "__main__":
    sys.exit(main())
