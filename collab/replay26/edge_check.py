#!/usr/bin/env python3
"""Independent check of willk30's one-edge limit (at most 3,005 words on edge 2 -> 0).

Written from the model in willk30's README / PROOF.md only (not from their edge_bound.py).
Model: the four-state restriction with the other eleven edges fixed (willk30's original lists;
here our 12-label files with label 4 = edge 2 -> 0 left out), start bit = start state in {0,1},
end bit = complement of the final state in {0,1}; a list W on edge 2 -> 0 is admissible only if
every compatible ordered triple of accepted walks of equal length is three copies of one walk.

1. F = ordered state triples reachable from compatible start triples by steps on fixed edges with
   a positive count; B = ordered triples from which fixed-edge steps with positive counts reach a
   triple that passes the end bits. Every element of F has a compatible prefix, every element of
   B a compatible suffix (coordinates of different steps are disjoint).
2. A word x is excluded if (2,s,t) in F and (0,u,v) in B for fixed edges s->u (list b), t->v
   (list c) with some (y,z) in Lb x Lc making (x,y,z) compatible, or (2,2,s) in F, (0,0,u) in B
   for a fixed edge s->u with some f in its list containing x (triple (x,x,f)). The walks differ
   on that step, so such x is in no admissible W. excl.c computes the remaining set R exactly.
3. matching.txt: disjoint pairs (x,x') of words of R, each with a violation using both: (x,x',f)
   compatible on a fixed edge as above, or x subset of x' (or reverse) with (2,2,2) in F and
   (0,0,0) in B. So an admissible W is inside R and holds at most one word of each pair:
   |W| <= |R| - #pairs.

Usage: python3 -I edge_check.py EXCL_BIN LISTDIR12 COUNTS12 MATCHING LIST_W
"""
import sys, os, subprocess, random
from itertools import product
import numpy as np

SRC = [0, 1, 0, 1, 2, 0, 2, 2, 3, 3, 3, 2]
DST = [1, 1, 0, 0, 0, 2, 2, 3, 0, 2, 3, 1]
FIXED = [a for a in range(12) if a != 4]
P1, P2 = 2305843009213692799, 2305843009213692671
ok = True


def check(c, msg):
    global ok
    print(("ok   " if c else "FAIL ") + msg)
    if not c:
        ok = False


def compat(x, y, z):
    return (x & y) == (x & z) == (y & z)


def run_excl(binp, prime, pairs, sups, files):
    arg_p = " ".join(f"{b},{c}" for b, c in pairs)
    arg_s = " ".join(str(d) for d in sups)
    r = subprocess.run([binp, str(prime), arg_p, arg_s] + files, capture_output=True, text=True, check=True)
    return [int(t) for t in r.stdout.split()]


def selftest(binp, tmp):
    """excl.c against brute force on small random lists"""
    rng = random.Random(7)
    os.makedirs(tmp, exist_ok=True)
    lists = [sorted(rng.sample(range(1 << 24), 150)) for _ in range(3)]
    files = []
    for i, l in enumerate(lists):
        p = os.path.join(tmp, f"t{i}.txt"); open(p, "w").write("".join(f"{x}\n" for x in l)); files.append(p)
    pairs, sups = [(0, 1), (2, 2)], [1]
    R = set(run_excl(binp, P1, pairs, sups, files))
    # test words: many built to be compatible with some (y, z), plus random ones and list words
    test = set(rng.sample(range(1 << 24), 3000))
    for _ in range(3000):
        b, c = rng.choice(pairs)
        y, z = rng.choice(lists[b]), rng.choice(lists[c])
        free = ~((y & z) | (y ^ z)) & 0xFFFFFF
        test.add((y & z) | (rng.getrandbits(24) & free))
    for f in lists[1]:
        test.add(f & rng.getrandbits(24))
    bad = 0; npos = 0
    for x in test:
        excluded = any(compat(x, y, z) for b, c in pairs for y in lists[b] for z in lists[c]) or \
            any((x & f) == x for d in sups for f in lists[d])
        npos += excluded
        if excluded == (x in R):
            bad += 1
    return bad, len(test), npos


def main():
    binp, ld, cpath, mpath, wpath = sys.argv[1:6]
    L = [np.array(sorted(int(t) for t in open(os.path.join(ld, f"L{a:02d}.txt")).read().split()), dtype=np.int64) for a in range(12)]
    C = {}
    for line in open(cpath):
        a, b, c, v = map(int, line.split()); C[a, b, c] = v
    import tempfile
    bad, nt, npos = selftest(binp, tempfile.mkdtemp())
    check(bad == 0, f"excl.c agrees with brute force on {nt} test words ({npos} excluded) for random small lists")

    # 1. F and B over ordered state triples, fixed edges only
    start = [t for t in product((0, 1), repeat=3) if sum(t) != 2]
    F = set(start); todo = list(start)
    while todo:
        s = todo.pop()
        for a, b, c in product(FIXED, repeat=3):
            if (SRC[a], SRC[b], SRC[c]) == s and C[a, b, c] > 0:
                t = (DST[a], DST[b], DST[c])
                if t not in F:
                    F.add(t); todo.append(t)
    final = [t for t in product((0, 1), repeat=3) if sum(1 - x for x in t) != 2]
    B = set(final); todo = list(final)
    while todo:
        t = todo.pop()
        for a, b, c in product(FIXED, repeat=3):
            if (DST[a], DST[b], DST[c]) == t and C[a, b, c] > 0:
                s = (SRC[a], SRC[b], SRC[c])
                if s not in B:
                    B.add(s); todo.append(s)
    srt = lambda S: sorted({"".join(map(str, sorted(t))) for t in S})
    print(f"     F: {len(F)} ordered ({len(srt(F))} sorted: {' '.join(srt(F))})")
    print(f"     B: {len(B)} ordered ({len(srt(B))} sorted: {' '.join(srt(B))})")

    # 2. exclusion
    pairs = sorted({tuple(sorted((b, c))) for b, c in product(FIXED, repeat=2)
                    if (2, SRC[b], SRC[c]) in F and (0, DST[b], DST[c]) in B})
    sups = [d for d in FIXED if (2, 2, SRC[d]) in F and (0, 0, DST[d]) in B]
    print(f"     list pairs for (x,y,z): {pairs}")
    print(f"     lists for (x,x,f): {sups}")
    files = [os.path.join(ld, f"L{a:02d}.txt") for a in range(12)]
    R1 = run_excl(binp, P1, pairs, sups, files)
    R2 = run_excl(binp, P2, pairs, sups, files)
    check(R1 == R2, "the two primes give the same remaining set")
    R = set(R1)
    print(f"     remaining words |R| = {len(R)}")
    W = [int(t) for t in open(wpath).read().split()]
    check(set(W) <= R, f"the list on edge 2 -> 0 ({len(W)} words) lies inside R")

    # 3. matching
    pr = [tuple(map(int, line.split())) for line in open(mpath) if line.strip()]
    flat = [x for p in pr for x in p]
    check(len(set(flat)) == len(flat), f"{len(pr)} pairs, pairwise disjoint ({len(flat)} distinct words)")
    check(set(flat) <= R, "every paired word lies in R")
    sub_ok = (2, 2, 2) in F and (0, 0, 0) in B
    edge_d = [d for d in FIXED if (2, 2, SRC[d]) in F and (0, 0, DST[d]) in B]
    nbad = 0
    for x, y in pr:
        if sub_ok and ((x & y) == x or (x & y) == y):
            continue
        need_in, need_out = x & y, x ^ y
        if any(np.any(((L[d] & need_in) == need_in) & ((L[d] & need_out) == 0)) for d in edge_d):
            continue
        nbad += 1
    check(nbad == 0, f"every pair has a violation using both words ({nbad} without)")
    bound = len(R) - len(pr)
    print(f"     bound: |W| <= |R| - #pairs = {len(R)} - {len(pr)} = {bound}")
    check(bound == len(W), f"the bound equals the size of the list ({len(W)}), so the list is maximum for this restriction")
    # also the list must be admissible for the one-word / pair tests: no matched pair inside W
    check(all(not (x in set(W) and y in set(W)) for x, y in pr), "the list holds at most one word of each pair")
    print("RESULT:", "PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
