#!/usr/bin/env python3
"""Group few-conflict candidates by a single existing word whose removal unblocks them.
Usage: python3 -I blockers.py CONFLICTS  -> top removal options by first-order net value."""
import sys
from collections import defaultdict
VAL = [9.746e-07, 6.445e-07, 6.446e-07, 4.263e-07, 3.985e-10, 5.908e-08, 3.652e-11, 4.512e-11,
       1.492e-10, 1.368e-11, 1.690e-11, 6.024e-10]
unl = defaultdict(list)
for l in open(sys.argv[1]):
    parts = l.rstrip('\n').split(' | ')
    a, x = map(int, parts[0].split())
    sets = []
    for p in parts[1:]:
        if p.startswith('S '):
            sets.append({tuple(map(int, p[2:].split(':')))})
        else:
            sets.append({tuple(map(int, q.split(':'))) for q in p.split(',')})
    common = set.intersection(*sets) if sets else set()
    for w in common:
        unl[w].append((a, x))
rows = []
for w, cs in unl.items():
    gain = sum(VAL[a] for a, _ in cs)
    rows.append((gain - VAL[w[0]], w, len(cs), sorted({a for a, _ in cs})))
rows.sort(reverse=True)
print("removable words that unblock something:", len(rows))
for r in rows[:25]:
    print(f"net {r[0]:+.3e}  remove {r[1]}  unblocks {r[2]} candidates in labels {r[3]}")
