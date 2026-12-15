#!/usr/bin/env python3
"""Build an explicit 50-point family from length-2 walks: every walk through state 2
(0->2->0 and 0->2->1) and a random sample of ordinary walks in {0,1}, encoded as
bit s0 | words on bits 1..24 and 25..48 | bit 49 = 1 - s2. Write one integer per line.
Usage: python3 -I explicit_k2.py LISTDIR OUT [SAMPLE]"""
import sys, random, os
LAB = [(0,0,1),(1,1,1),(2,0,0),(3,1,0),(4,2,0),(5,0,2),(6,2,2),(7,2,3),(8,3,0),(9,3,2),(10,3,3),(11,2,1)]
ld, out = sys.argv[1], sys.argv[2]; sample = int(sys.argv[3]) if len(sys.argv) > 3 else 400000
L = [list(map(int, open(os.path.join(ld, f"L{l:02d}.txt")).read().split())) for l in range(12)]
def enc(s0, w1, w2, s2): return s0 | (w1 << 1) | (w2 << 25) | ((1 - s2) << 49)
fam = set()
for a in (5,):
    for b in (4, 11):
        for w1 in L[a]:
            for w2 in L[b]:
                fam.add(enc(0, w1, w2, LAB[b][2]))
n_special = len(fam)
rng = random.Random(7)
ordinary = [l for l in range(4)]
while len(fam) < n_special + sample:
    a = rng.choice(ordinary); s0, s1 = LAB[a][1], LAB[a][2]
    b = rng.choice([l for l in ordinary if LAB[l][1] == s1])
    fam.add(enc(s0, rng.choice(L[a]), rng.choice(L[b]), LAB[b][2]))
open(out, "w").write("".join(f"{x}\n" for x in sorted(fam)))
print("walks through state 2:", n_special, " total family:", len(fam))
