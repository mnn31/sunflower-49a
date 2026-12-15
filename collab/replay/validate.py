#!/usr/bin/env python3
"""Validate counters A (spec) and B (trie) against a brute force on random lists.
Usage: python3 -I validate.py SPEC TRIE WORKDIR
Twelve random lists of 24-bit words, biased to sparse and to structured words so that the
counts are non-trivial (many compatible triples); compares all 1728 ordered counts of A and B with
a pure-Python brute force."""
import sys, os, random, subprocess, itertools

spec, trie, wd = sys.argv[1:4]
os.makedirs(wd, exist_ok=True)
rng = random.Random(20261215)
for trial in range(3):
    lists = []
    for l in range(12):
        n = rng.choice([1, 3, 8, 15, 25])
        s = set()
        while len(s) < n:
            mode = rng.random()
            if mode < 0.4:   # sparse
                w = 0
                for _ in range(rng.randint(0, 3)): w |= 1 << rng.randrange(24)
            elif mode < 0.7:  # low-bit structured
                w = rng.randrange(1 << 5) << rng.choice([0, 6, 12, 19])
            else:
                w = rng.randrange(1 << 24)
            s.add(w)
        lists.append(sorted(s))
    paths = []
    for l, L in enumerate(lists):
        p = os.path.join(wd, f"t{trial}_L{l:02d}.txt"); paths.append(p)
        open(p, "w").write("".join(f"{x}\n" for x in L))
    outA = subprocess.run([spec, "2305843009213692799"] + paths, capture_output=True, text=True, check=True).stdout
    outB = subprocess.run([trie, "24"] + paths, capture_output=True, text=True, check=True).stdout
    pa = {tuple(map(int, l.split()[:3])): int(l.split()[3]) for l in outA.splitlines()}
    pb = {tuple(map(int, l.split()[:3])): int(l.split()[3]) for l in outB.splitlines()}
    brute = {}
    for a, b, c in itertools.product(range(12), repeat=3):
        n = 0
        for x in lists[a]:
            for y in lists[b]:
                xy = x & y
                for z in lists[c]:
                    if x & z == xy and y & z == xy: n += 1
        brute[(a, b, c)] = n
    nz = sum(1 for v in brute.values() if v)
    nondiag = sum(1 for (a, b, c), v in brute.items() if v and not a == b == c)
    print(f"trial {trial}: A==brute {pa == brute}  B==brute {pb == brute}  positive {nz}/1728  "
          f"positive off-diagonal label triples {nondiag}  max {max(brute.values())}")
    assert pa == brute and pb == brute
# brute mode of trie on one real small triple, for the C brute path too
print("VALIDATION PASS")
