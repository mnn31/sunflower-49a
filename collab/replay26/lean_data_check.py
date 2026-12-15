#!/usr/bin/env python3
"""Check that the word data in willk30's Walk49/Data.lean equals the raw lists, edge by edge.
Own parser (not their compare_words.py): each edge (i, j) holds rows <c, wA, wB>, the Cartesian
product {c} x wA x wB of a 4-bit core and two lists of 10-bit words. We expand every row under
each of the bit layouts (core, A, B) -> core | A << 4 | B << 14 and the reverse, and require that
one layout reproduces every raw list exactly, with no word produced twice.
Usage: python3 -I lean_data_check.py DATA_LEAN EDGES26 LISTDIR"""
import re, sys, os
from collections import Counter
text = open(sys.argv[1]).read()
W = {int(k): [int(t) for t in v.split(",") if t.strip()] for k, v in re.findall(r"def w(\d+) : List ℕ := \[([^\]]*)\]", text)}
rows = {}
for i, j, body in re.findall(r"\|\s*(\d+),\s*(\d+)\s*=>\s*\[(.*?)\]\s*(?=\||end|\n\s*\|)", text, flags=re.S):
    rows[int(i), int(j)] = [(int(c), int(a), int(b)) for c, a, b in re.findall(r"⟨(\d+),w(\d+),w(\d+)⟩", body)]
edges = [tuple(map(int, l.split())) for l in open(sys.argv[2]) if l.strip()]
lists = {l: [int(t) for t in open(os.path.join(sys.argv[3], f"{l}.txt")).read().split()] for _, _, l in edges}
print(f"parsed {len(W)} word lists, {len(rows)} edge entries, {sum(len(r) for r in rows.values())} rows")
assert all(0 <= x < 1024 for v in W.values() for x in v)
layouts = {"core|A<<4|B<<14": lambda c, a, b: c | a << 4 | b << 14,
           "core|B<<4|A<<14": lambda c, a, b: c | b << 4 | a << 14}
for name, f in layouts.items():
    good = 0; dup = 0; pairs = 0
    for i, j, l in edges:
        words = [f(c, a, b) for c, wa, wb in rows.get((i, j), []) for a in W[wa] for b in W[wb]]
        pairs += len(words)
        dup += len(words) - len(set(words))
        good += (Counter(words) == Counter(lists[l]))
    print(f"layout {name}: {good}/{len(edges)} edges equal their raw list, {dup} duplicates, {pairs} edge-word pairs")
    if good == len(edges) and dup == 0:
        extra = set(rows) - {(i, j) for i, j, _ in edges}
        print("extra edge entries in Data.lean:", sorted(extra) if extra else "none")
        print("RESULT: PASS")
        sys.exit(0)
print("RESULT: FAIL"); sys.exit(1)
