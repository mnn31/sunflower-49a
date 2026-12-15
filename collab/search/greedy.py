#!/usr/bin/env python3
"""Exchange search: remove one existing word w, add a mutually compatible subset of the
candidates it unblocks. Exact local checks (numpy) for every triple with two or three new words;
triples with one new word are already clean (the candidate's only conflicts contain w).
Prints the best exchanges by first-order value; anything kept must pass the full checkers.

Usage: python3 -I greedy.py LISTDIR CONFLICTS [TOP]
"""
import sys, os
import numpy as np
from collections import defaultdict

SRC = [0, 1, 0, 1, 2, 0, 2, 2, 3, 3, 3, 2]
DST = [1, 1, 0, 0, 0, 2, 2, 3, 0, 2, 3, 1]
RS = {"000", "001", "003", "012", "022", "023", "111", "122", "133", "222", "223", "333"}
VAL = [9.746e-07, 6.445e-07, 6.446e-07, 4.263e-07, 3.985e-10, 5.908e-08, 3.652e-11, 4.512e-11,
       1.492e-10, 1.368e-11, 1.690e-11, 6.024e-10]


def inR(a, b, c):
    return "".join(map(str, sorted((a, b, c)))) in RS


def bad_labels(a, b, c):
    """source triple in R and (dst not in R or dst constant)"""
    if not inR(SRC[a], SRC[b], SRC[c]):
        return False
    d = (DST[a], DST[b], DST[c])
    return (not inR(*d)) or (d[0] == d[1] == d[2])


def load(listdir):
    words, labs = [], []
    for l in range(12):
        w = [int(t) for t in open(os.path.join(listdir, f"L{l:02d}.txt")).read().split()]
        words += w; labs += [l] * len(w)
    return np.array(words, dtype=np.int64), np.array(labs, dtype=np.int64)


def pair_ok(p, q, Zw, Zl, extra):
    """p=(a,x), q=(b,y), new words, distinct. Check all triples {p,q,z} for z in lists+extra and
    z in {p,q} (repeated item)."""
    (a, x), (b, y) = p, q
    xy = x & y
    # z ranges over existing words (numpy) -- bad label triples only
    badz = np.array([bad_labels(a, b, c) for c in range(12)])
    m = badz[Zl] & ((Zw & x) == xy) & ((Zw & y) == xy)
    if m.any():
        return False
    for (c, z) in extra + [p, q]:
        if bad_labels(a, b, c) and (z & x) == xy and (z & y) == xy:
            # z == p or q: repeated item, triple (p,q,p) compatible iff x subset y (or reverse)
            return False
    return True


def main():
    listdir, conf = sys.argv[1], sys.argv[2]
    top = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    Zw, Zl = load(listdir)
    unl = defaultdict(list)
    for l in open(conf):
        parts = l.rstrip("\n").split(" | ")
        a, x = map(int, parts[0].split())
        sets = []
        for p in parts[1:]:
            if p.startswith("S "):
                sets.append({tuple(map(int, p[2:].split(":")))})
            else:
                sets.append({tuple(map(int, q.split(":"))) for q in p.split(",")})
        if not sets:
            continue
        for w in set.intersection(*sets):
            unl[w].append((a, x))
    order = sorted(unl, key=lambda w: -(sum(VAL[a] for a, _ in unl[w]) - VAL[w[0]]))
    res = []
    for w in order[:top]:
        keep = ~((Zw == w[1]) & (Zl == w[0]))
        zw, zl = Zw[keep], Zl[keep]
        chosen = []
        for c in sorted(unl[w], key=lambda t: -VAL[t[0]]):
            ok = all(pair_ok(c, d, zw, zl, [e for e in chosen if e != d]) for d in chosen)
            if ok:
                chosen.append(c)
        net = sum(VAL[a] for a, _ in chosen) - VAL[w[0]]
        res.append((net, w, chosen, len(unl[w])))
    res.sort(key=lambda r: -r[0])
    for net, w, ch, n in res[:20]:
        print(f"net {net:+.3e} remove {w} add {len(ch)}/{n}: {ch}")


if __name__ == "__main__":
    main()
