#!/usr/bin/env python3
"""Merged exchanges for the k-state model (26-state version of round.py, --multi logic).

Input: the current lists (LISTDIR/N.txt), the edge table, the counts (for the invariant R), and
conflicts of few-conflict candidates (conf26.c output). Each candidate (most valuable first, or
in random order with --plateau SEED) may remove the cheapest existing word of each of its
conflicts, if its first-order value exceeds the value removed. Triples that contain two or three
new words are checked exactly against the current state (vectorised), so the output keeps the
invariant R as far as single-word and pair interactions go. The output lists MUST still be
re-verified from scratch (spec + trie + proof26.py).

Usage: python3 -I round26.py EDGES LISTDIR COUNTS CONFLICTS OUTDIR [--plateau SEED]
"""
import sys, os, random
import numpy as np
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scan26 import reach, bad_patterns  # noqa: E402


def sensitivities(edges, size, n):
    M = np.zeros((n, n))
    for i, j, l in edges:
        M[i, j] = size[l]
    w, V = np.linalg.eig(M); k = np.argmax(w.real); rho = w[k].real; r = np.abs(V[:, k].real)
    w2, U = np.linalg.eig(M.T); k2 = np.argmax(w2.real); lf = np.abs(U[:, k2].real)
    den = lf @ r; rate = rho ** (1 / 24)
    val = [0.0] * len(size)
    for i, j, l in edges:
        val[l] += rate / 24 * lf[i] * r[j] / den / rho
    return val


class State:
    def __init__(self, ld, nl):
        w, l = [], []
        for lab in range(nl):
            ws = [int(t) for t in open(os.path.join(ld, f"{lab}.txt")).read().split()]
            w += ws; l += [lab] * len(ws)
        self.w = np.array(w, dtype=np.int64); self.l = np.array(l, dtype=np.int64)
        self.alive = np.ones(len(w), dtype=bool)
        self.index = {(lab, x): i for i, (x, lab) in enumerate(zip(w, l))}

    def remove(self, item):
        self.alive[self.index[item]] = False

    def add(self, item):
        a, x = item
        self.index[item] = len(self.w)
        self.w = np.append(self.w, x); self.l = np.append(self.l, a); self.alive = np.append(self.alive, True)


def main():
    ep, ld, cp, conf, out = sys.argv[1:6]
    plateau = int(sys.argv[sys.argv.index("--plateau") + 1]) if "--plateau" in sys.argv else None
    edges = [tuple(map(int, l.split())) for l in open(ep) if l.strip()]
    n = 1 + max(max(i, j) for i, j, _ in edges); nl = 1 + max(l for _, _, l in edges)
    C = {}
    for line in open(cp):
        a, b, c, v = map(int, line.split()); C[a, b, c] = v
    R, outg = reach(edges, C, nl)
    pairs, sups, _ = bad_patterns(edges, R, outg)
    BAD = np.zeros((nl, nl, nl), dtype=bool)
    for a in range(nl):
        for b, c in pairs[a]:
            for x, y in ((b, c), (c, b)):
                BAD[a, x, y] = True
    # BAD must be symmetric under all permutations (R is permutation-closed)
    assert all(BAD[a, b, c] == BAD[b, a, c] == BAD[c, b, a] for a in range(nl) for b in range(nl) for c in range(nl))
    st = State(ld, nl)
    size = [int(np.sum(st.l == lab)) for lab in range(nl)]
    VAL = sensitivities(edges, size, n)

    def pair_ok(p, q):
        (a, x), (b, y) = p, q
        xy = x & y
        m = st.alive & BAD[a, b][st.l] & ((st.w & x) == xy) & ((st.w & y) == xy)
        if m.any():
            return False
        if BAD[a, b, a] and (x & y) == x:
            return False
        if BAD[a, b, b] and (x & y) == y:
            return False
        return True

    cands = []
    for line in open(conf):
        parts = line.rstrip("\n").split(" | ")
        a, x = map(int, parts[0].split())
        sets = [{tuple(map(int, p[2:].split(":")))} if p.startswith("S ")
                else {tuple(map(int, q.split(":"))) for q in p.split(",")} for p in parts[1:]]
        cands.append(((a, x), sets))
    if plateau is None:
        cands.sort(key=lambda t: -VAL[t[0][0]])
    else:
        random.Random(plateau).shuffle(cands)
    original = set(st.index)
    added, removed, gain = [], set(), 0.0
    for c, sets in cands:
        if c in st.index:
            continue
        newrem = set(); okc = True
        for cs in sets:
            if any(w in removed or w in newrem for w in cs):
                continue
            opts = [w for w in cs if w in original]
            if not opts:
                okc = False; break
            newrem.add(min(opts, key=lambda w: VAL[w[0]]))
        if not okc:
            continue
        cost = sum(VAL[w[0]] for w in newrem)
        if VAL[c[0]] < cost - 1e-22 or (plateau is None and VAL[c[0]] <= cost):
            continue
        for w in newrem:
            st.remove(w)
        if all(pair_ok(c, d) for d in added):
            st.add(c); added.append(c); removed |= newrem; gain += VAL[c[0]] - cost
        else:
            for w in newrem:
                st.alive[st.index[w]] = True
    os.makedirs(out, exist_ok=True)
    for lab in range(nl):
        ws = sorted(int(x) for x, l, al in zip(st.w, st.l, st.alive) if l == lab and al)
        open(os.path.join(out, f"{lab}.txt"), "w").write("".join(f"{x}\n" for x in ws))
    print(f"removed {len(removed)} {dict(Counter(a for a, _ in removed))}  "
          f"added {len(added)} {dict(Counter(a for a, _ in added))}  first-order gain {gain:.3e}")


if __name__ == "__main__":
    main()
