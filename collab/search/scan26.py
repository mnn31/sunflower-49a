#!/usr/bin/env python3
"""Single-word extension scan for a k-state walk certificate (willk30's 26-state graph).

Invariant: the set R of ordered state triples reachable from the compatible start triples
(as in ../replay/proof26.py). A new word x added to list l sits on every edge that uses l. Adding
x keeps R invariant and keeps property P iff no compatible word triple using x makes a step from
a triple in R to a "bad" destination: one outside R, or a constant triple reached by a step that
is not one edge used three times with the diagonal word triple. By the symmetry of R it is enough
to put x in the first position:
  (x, y, z), edges (e1, e2, e3), e1 on list l, y in L(e2), z in L(e3): list pair (L(e2), L(e3));
  (x, x, z), edges (e1, e2, e3), e1 and e2 on list l, z in L(e3): x subset of z;
  (x, x, x), edges e1, e2, e3 all on list l: always compatible (must not occur at all).
excl.c computes, for all 2^24 words x at once, whether any such (y, z) or z exists.
Word triples with two different new words are NOT covered: a batch of additions must be
re-verified (spec + trie + proof26.py), and pairs of new words are checked by pair26.py.

Usage: python3 -I scan26.py EXCL EDGES LISTDIR COUNTS OUTDIR [LIST ...]
Writes OUTDIR/cand_L.txt (admissible words not yet in list L), OUTDIR/patterns.txt (input of
conf26.c) and prints a summary. With env SCAN_T=T it writes instead OUTDIR/few_L.txt: lines
"L x G S" for the words blocked by at most T conflicting (y, z) pairs / supersets.
"""
import sys, os, subprocess
from itertools import product
from collections import defaultdict

P1, P2 = 2305843009213692799, 2305843009213692671


def reach(edges, C, nl):
    out = defaultdict(list)
    for e, (i, j, l) in enumerate(edges):
        out[i].append(e)
    start = [t for t in product((0, 1), repeat=3) if sum(t) != 2]
    R = set(start); todo = list(start)
    while todo:
        s = todo.pop()
        for e1, e2, e3 in product(out[s[0]], out[s[1]], out[s[2]]):
            if C[edges[e1][2], edges[e2][2], edges[e3][2]]:
                t = (edges[e1][1], edges[e2][1], edges[e3][1])
                if t not in R:
                    R.add(t); todo.append(t)
    return R, out


def bad_patterns(edges, R, out):
    """for each list l: set of list pairs (b, c) and set of lists d that must stay incompatible"""
    pairs = defaultdict(set); sups = defaultdict(set); triple_issue = defaultdict(int)
    for s in R:
        for e1, e2, e3 in product(out[s[0]], out[s[1]], out[s[2]]):
            d = (edges[e1][1], edges[e2][1], edges[e3][1])
            same = e1 == e2 == e3
            if d in R and not (d[0] == d[1] == d[2]):
                continue
            if d in R and same:
                # constant destination via one edge: only the diagonal is allowed. For a new word
                # x on that edge, any (x, y, z) with y, z existing words of the list is
                # non-diagonal, so the pair (l, l) is forbidden; (x, x, z) with z != x likewise.
                pass
            l1, l2, l3 = edges[e1][2], edges[e2][2], edges[e3][2]
            pairs[l1].add(tuple(sorted((l2, l3))))
            if l2 == l1:
                sups[l1].add(l3)
            if l2 == l1 and l3 == l1 and not same:
                triple_issue[l1] += 1
    return pairs, sups, triple_issue


def main():
    excl, ep, ld, cp, outdir = sys.argv[1:6]
    only = [int(t) for t in sys.argv[6:]]
    edges = [tuple(map(int, l.split())) for l in open(ep) if l.strip()]
    nl = 1 + max(l for _, _, l in edges)
    C = {}
    for line in open(cp):
        a, b, c, v = map(int, line.split()); C[a, b, c] = v
    R, out = reach(edges, C, nl)
    print(f"reachable ordered triples: {len(R)}")
    pairs, sups, tri = bad_patterns(edges, R, out)
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "patterns.txt"), "w") as f:
        for l in range(nl):
            f.write(f"{l} | " + " ".join(f"{b},{c}" for b, c in sorted(pairs[l])) + " | "
                    + " ".join(str(d) for d in sorted(sups[l])) + "\n")
    T = int(os.environ.get("SCAN_T", "0"))
    files = [os.path.join(ld, f"{l}.txt") for l in range(nl)]
    for l in (only or range(nl)):
        if tri[l]:
            print(f"list {l}: (x,x,x) on distinct edges reaches a bad triple ({tri[l]} patterns): nothing can be added")
            open(os.path.join(outdir, f"cand_{l}.txt"), "w").close(); continue
        ap = " ".join(f"{b},{c}" for b, c in sorted(pairs[l]))
        asup = " ".join(str(d) for d in sorted(sups[l]))
        if T > 0:
            env = dict(os.environ, EXCL_T=str(T))
            r = subprocess.run([excl, str(P1), ap, asup] + files, capture_output=True, text=True, check=True, env=env)
            lines = [f"{l} {t}\n" for t in r.stdout.splitlines()]
            open(os.path.join(outdir, f"few_{l}.txt"), "w").write("".join(lines))
            print(f"list {l}: {len(lines)} words with 1..{T} conflicts", flush=True)
            continue
        res = []
        for p in (P1, P2):
            r = subprocess.run([excl, str(p), ap, asup] + files, capture_output=True, text=True, check=True)
            res.append([int(t) for t in r.stdout.split()])
        assert res[0] == res[1], f"primes disagree on list {l}"
        have = set(int(t) for t in open(files[l]).read().split())
        cand = [x for x in res[0] if x not in have]
        # existing words must themselves pass the (x,y,z) part only if the check excludes self
        # pairs; they do not in general (x with y = x), so they are just removed here.
        open(os.path.join(outdir, f"cand_{l}.txt"), "w").write("".join(f"{x}\n" for x in cand))
        print(f"list {l}: {len(pairs[l])} list pairs, {len(sups[l])} superset lists, "
              f"admissible new words: {len(cand)}", flush=True)


if __name__ == "__main__":
    main()
