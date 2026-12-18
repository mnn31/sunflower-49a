#!/usr/bin/env python3
"""Add a new state N = n (no in-edges yet) whose out-edges copy a subset of state j's.
usage: python3 -I newstate49.py IN OUT J MODE [SEED]
MODE: all | drop:A,B (drop out-edges to targets A,B) | keep:A,B | frac:F (keep fraction F of words, random)
The relation is kept; run a round with REL=big so triples with N come from the largest valid relation."""
import sys, random
sys.path.insert(0, __import__("os").path.dirname(__file__))
from autedit import read, write
inp, out, j, mode = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
rng = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
n, R, E = read(inp)
N = n
for (i, a), W in list(E.items()):
    if i != j: continue
    kind, _, arg = mode.partition(":")
    if kind == "drop" and str(a) in arg.split(","): continue
    if kind == "keep" and str(a) not in arg.split(","): continue
    W2 = [w for w in W if kind != "frac" or rng.random() < float(arg)]
    if W2: E[N, a] = list(W2)
write(out, n + 1, R, E)
