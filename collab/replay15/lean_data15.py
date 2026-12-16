#!/usr/bin/env python3
"""Own check that Lean/Data.lean and Lean/States.lean match the raw lists and the stated rule.

usage: python3 -I lean_data15.py LEANDIR LISTDIR

Parses the trie nodes "def nK : T := .nil | .tip | .fork nA nB" and the 4 x 4 edge table,
expands each trie with words(.fork l r) = push false (words l) U push true (words r),
push b x = 2x + b, words(.tip) = {0}, words(.nil) = {} (C49a/Sound.lean), so the root fork
splits on the lowest bit. Compares with LISTDIR/(4i+j).txt. Also decodes the 64-bit mask
of `allowed` in States.lean and compares it with the six excluded sorted triples.
"""
import sys, re, itertools
from functools import lru_cache

lean, lists = sys.argv[1], sys.argv[2]
src = open(f"{lean}/Data.lean").read()
nodes = {}
for k, body in re.findall(r"def n(\d+) : T := (\.nil|\.tip|\.fork n\d+ n\d+)", src):
    nodes[int(k)] = body
sys.setrecursionlimit(10000)


@lru_cache(None)
def words(k):
    b = nodes[k]
    if b == ".nil":
        return frozenset()
    if b == ".tip":
        return frozenset([0])
    l, r = map(int, re.findall(r"n(\d+)", b))
    assert l < k and r < k, "node refers forward"
    return frozenset([2 * x for x in words(l)] + [2 * x + 1 for x in words(r)])


@lru_cache(None)
def depth(k):
    b = nodes[k]
    if b in (".nil",):
        return None
    if b == ".tip":
        return 0
    l, r = map(int, re.findall(r"n(\d+)", b))
    ds = {depth(l), depth(r)} - {None}
    assert len(ds) == 1, f"node n{k} has uneven depth"
    return ds.pop() + 1


m = re.search(r"def edge : State → State → T :=\s*!\[(.*?)\]\s*\n\s*\nend", src, re.S)
table = re.findall(r"!\[(n\d+), (n\d+), (n\d+), (n\d+)\]", m.group(1))
assert len(table) == 4
ok = True
for i in range(4):
    for j in range(4):
        k = int(table[i][j][1:])
        W = words(k)
        raw = [int(x) for x in open(f"{lists}/{4*i+j}.txt").read().split()]
        d = depth(k)
        same = W == frozenset(raw) and len(raw) == len(set(raw)) and (d in (None, 15))
        ok &= same
        print(f"edge {i}->{j}: n{k}, depth {d}, {len(W)} words, raw {len(raw)}: {'equal' if same else 'DIFFERENT'}")
print(f"{len(nodes)} trie nodes parsed")

st = open(f"{lean}/States.lean").read()
mask = int(re.search(r"\(0x([0-9a-f]+) : ℕ\)\.testBit", st).group(1), 16)
EXCL = {(0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (1, 1, 2), (1, 1, 3)}
rule = all(((mask >> ((i * 4 + j) * 4 + k)) & 1) == (tuple(sorted((i, j, k))) not in EXCL)
           for i, j, k in itertools.product(range(4), repeat=3))
print("allowed mask in States.lean matches the six excluded sorted triples:", rule)
mrow = re.search(r"def M : State → State → ℕ :=\s*!\[(.*?)\]\n", st).group(1)
print("States.lean M:", mrow)
print("RESULT", "PASS" if ok and rule else "FAIL")
sys.exit(0 if ok and rule else 1)
