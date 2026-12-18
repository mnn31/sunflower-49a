#!/usr/bin/env python3
"""Provenance of an automaton's words. usage: python3 -I prov49.py DU_AUT WRIGHT_AUT NEW_AUT
Counts, per edge and in total, the words of NEW that are in Du's automaton, added by Wright,
or new here, and the words of Du / Wright that NEW drops."""
import sys
def read(p):
    t = list(map(int, open(p).read().split())); n, nt = t[0], t[1]; q = 2 + 3 * nt
    R = {tuple(t[2 + 3 * k:5 + 3 * k]) for k in range(nt)}
    E = {}; ne = t[q]; q += 1
    for _ in range(ne):
        i, a, c = t[q:q + 3]; q += 3; E[i, a] = set(t[q:q + c]); q += c
    return R, E
(Rd, Du), (Rw, Wr), (Rn, Nw) = (read(p) for p in sys.argv[1:4])
keys = sorted(set(Du) | set(Wr) | set(Nw))
tot = dict(du=0, wr=0, new=0, drop_du=0, drop_wr=0)
print("edge  total  fromDu  fromWright  new  droppedDu  droppedWright")
for k in keys:
    d, w, n = Du.get(k, set()), Wr.get(k, set()), Nw.get(k, set())
    a = len(n & d); b = len((n & w) - d); c = len(n - w - d); x = len(d - n); y = len((w - d) - n)
    for key, v in zip(tot, (a, b, c, x, y)): tot[key] += v
    if b or c or x or y or a != len(d):
        print(f"{k[0]}->{k[1]}  {len(n)}  {a}  {b}  {c}  {x}  {y}")
print(f"total words {sum(len(v) for v in Nw.values())}: from Du {tot['du']}, added by Wright {tot['wr']}, new {tot['new']}; "
      f"dropped: Du {tot['drop_du']}, Wright {tot['drop_wr']}")
print(f"relation: {len(Rn)} triples ({len(Rn & Rw)} in Wright's, {len(Rn - Rw)} not)")
