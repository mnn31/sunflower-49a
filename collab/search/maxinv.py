#!/usr/bin/env python3
"""Greatest invariant for given counts: the largest set R of ordered state triples such that
(1) no non-constant triple of R passes the end gadget, (2) from R every positive step lands in R,
(3) every positive step from R into a constant triple is diagonal-only. Start triples must lie in R.
Usage: python3 -I maxinv.py LISTDIR COUNTS"""
import sys, os, itertools
SRC = [0, 1, 0, 1, 2, 0, 2, 2, 3, 3, 3, 2]
DST = [1, 1, 0, 0, 0, 2, 2, 3, 0, 2, 3, 1]
size = [len(open(os.path.join(sys.argv[1], f"L{l:02d}.txt")).read().split()) for l in range(12)]
C = {}
for line in open(sys.argv[2]):
    a, b, c, n = map(int, line.split()); C[(a, b, c)] = n
def endbad(t):
    return all(x in (0, 1) for x in t) and sum(1 - x for x in t) != 2 and len(set(t)) > 1
R = {t for t in itertools.product(range(4), repeat=3) if not endbad(t)}
changed = True
while changed:
    changed = False
    for t in sorted(R):
        ok = True
        for a, b, c in itertools.product(range(12), repeat=3):
            if (SRC[a], SRC[b], SRC[c]) != t or C[(a, b, c)] == 0: continue
            d = (DST[a], DST[b], DST[c])
            if d not in R or (d[0] == d[1] == d[2] and not (a == b == c and C[(a, a, a)] == size[a])):
                ok = False; break
        if not ok:
            R.discard(t); changed = True
start = {s for s in itertools.product((0, 1), repeat=3) if sum(s) != 2}
print("start triples inside:", start <= R)
srt = sorted({"".join(map(str, sorted(t))) for t in R})
full = all(tuple(p) in R for s in srt for p in itertools.permutations(map(int, s)))
print("greatest invariant:", len(R), "ordered triples; symmetric:", full)
print(" ".join(srt))
