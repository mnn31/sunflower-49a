#!/usr/bin/env python3
"""Relations, validity and rate for a 15-bit walk automaton (Du / Wright format).

usage: python3 -I rel49.py AUT COUNTS [--write-closure OUT] [--write-big OUT] [--sens OUT]

COUNTS: output of cnt49 (ordered edge triple counts, edge order of AUT).
Rules (Kirschenman / Du walk lemma): R must contain every ordered start triple (states in
{0,1}, sum != 2), no permutation of (0,1,1), and satisfy the layer condition: for every
(i,j,k) in R and destinations (a,b,c) with a positive count on edges (i,a),(j,b),(k,c),
(a,b,c) is in R, and if a = b = c then i = j = k and the count equals the list size
(only identical word triples).
"""
import sys, itertools
import numpy as np

START = [t for t in itertools.product((0, 1), repeat=3) if sum(t) != 2]
ENDBAD = {(0, 1, 1), (1, 0, 1), (1, 1, 0)}


def read_aut(p):
    tok = open(p).read().split()
    it = iter(tok)
    n = int(next(it)); nt = int(next(it))
    R = set()
    for _ in range(nt):
        R.add((int(next(it)), int(next(it)), int(next(it))))
    ne = int(next(it))
    edges, words = [], []
    for _ in range(ne):
        i, a, c = int(next(it)), int(next(it)), int(next(it))
        edges.append((i, a)); words.append([int(next(it)) for _ in range(c)])
    return n, R, edges, words


def read_counts(p, ne):
    C = np.zeros((ne, ne, ne), dtype=np.int64)
    with open(p) as f:
        for line in f:
            a, b, c, v = map(int, line.split())
            C[a, b, c] = v
    return C


def steps(n, edges, C):
    """succ[(i,j,k)] = list of (a,b,c, count) with positive count."""
    by_src = {}
    for e, (i, a) in enumerate(edges):
        by_src.setdefault(i, []).append((e, a))
    succ = {}
    for t in itertools.product(range(n), repeat=3):
        out = []
        for e1, a in by_src.get(t[0], []):
            for e2, b in by_src.get(t[1], []):
                for e3, c in by_src.get(t[2], []):
                    v = C[e1, e2, e3]
                    if v:
                        out.append(((a, b, c), int(v), (e1, e2, e3)))
        succ[t] = out
    return succ


def step_ok(t, s, v, es, sizes):
    a, b, c = s
    if a == b == c:
        return t[0] == t[1] == t[2] and es[0] == es[1] == es[2] and v == sizes[es[0]]
    return True


def violations(R, succ, sizes):
    bad = []
    for t in R:
        for s, v, es in succ[t]:
            if s not in R or not step_ok(t, s, v, es, sizes):
                bad.append((t, s, v))
    for t in START:
        if t not in R:
            bad.append(("start missing", t))
    for t in ENDBAD:
        if t in R:
            bad.append(("end triple in R", t))
    return bad


def closure(succ):
    seen, todo = set(START), list(START)
    while todo:
        t = todo.pop()
        for s, v, es in succ[t]:
            if s not in seen:
                seen.add(s); todo.append(s)
    return seen


def biggest(n, succ, sizes):
    """Greatest set G of ordered triples with no end triple, every step from G into G,
    and every constant destination legal. Valid iff it contains all start triples."""
    G = set(t for t in itertools.product(range(n), repeat=3) if t not in ENDBAD)
    changed = True
    while changed:
        changed = False
        for t in list(G):
            for s, v, es in succ[t]:
                if s not in G or not step_ok(t, s, v, es, sizes):
                    G.discard(t); changed = True; break
    return G


def rate(n, edges, sizes):
    M = np.zeros((n, n))
    for e, (i, a) in enumerate(edges):
        M[i, a] = sizes[e]
    w, V = np.linalg.eig(M)
    k = int(np.argmax(w.real)); rho = w[k].real
    r = np.abs(V[:, k].real)
    wl, VL = np.linalg.eig(M.T)
    kl = int(np.argmax(wl.real)); l = np.abs(VL[:, kl].real)
    return M, rho, l, r


def main(argv):
    args = argv[1:]
    opts = {}
    for key in ("--write-closure", "--write-big", "--sens"):
        if key in args:
            i = args.index(key); opts[key] = args[i + 1]; args = args[:i] + args[i + 2:]
    aut, cnt = args
    n, R, edges, words = read_aut(aut)
    sizes = [len(w) for w in words]
    C = read_counts(cnt, len(edges))
    succ = steps(n, edges, C)
    sym = all(tuple(p) in R for t in R for p in itertools.permutations(t))
    diag = all((i, i, i) in R for i in range(n))
    v = violations(R, succ, sizes)
    cl, G = closure(succ), biggest(n, succ, sizes)
    print(f"states {n}, edges {len(edges)}, words {sum(sizes)}, |R| {len(R)}, symmetric {sym}, all diagonals {diag}")
    print(f"layer violations of R: {len(v)} {v[:5]}")
    print(f"forward closure: {len(cl)} triples, subset of R {cl <= R}, equal to R {cl == R}")
    print(f"largest valid relation: {len(G)} triples, contains starts {all(t in G for t in START)}, contains R {R <= G}")
    M, rho, l, r = rate(n, edges, sizes)
    print(f"rho {rho:.12f} rate {rho ** (1 / 15):.15f}")
    if "--sens" in opts:
        with open(opts["--sens"], "w") as f:
            for i in range(n):
                for a in range(n):
                    val = (rho ** (1 / 15)) / 15 * l[i] * r[a] / (l @ r) / rho
                    f.write(f"{i} {a} {val:.6e}\n")
    for key, S in (("--write-closure", cl), ("--write-big", G)):
        if key in opts:
            with open(opts[key], "w") as f:
                for t in sorted(S):
                    f.write("%d %d %d\n" % t)
    return 0 if not v else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
