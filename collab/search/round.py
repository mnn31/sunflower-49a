#!/usr/bin/env python3
"""One round of merged 1-for-k exchanges.

Input: current lists, the conflicts of few-conflict candidates (conf output). For each existing
word w, the candidates whose every conflict contains w become admissible once w is removed.
Exchanges (remove w, add a compatible subset of what it frees) with positive first-order value are
merged greedily into one new state. Every triple that contains two or three new words is checked
exactly against the current state (vectorised); triples with one new word are clean by the
candidate scan. The output lists MUST still be re-verified by the full counters and proof.py.

Usage: python3 -I round.py LISTDIR CONFLICTS OUTDIR [--multi]
--multi: instead of one blocker per exchange, each candidate (most valuable first) may remove
any set of existing words that hits all its conflicts (cheapest word of each conflict), if its
value exceeds the value of the words removed.
--plateau SEED: as --multi, in random order, also accepting value-neutral exchanges (to leave a
local optimum; the next scan may then find improving moves).
"""
import sys, os
import numpy as np
from collections import defaultdict

SRC = [0, 1, 0, 1, 2, 0, 2, 2, 3, 3, 3, 2]
DST = [1, 1, 0, 0, 0, 2, 2, 3, 0, 2, 3, 1]
RS = {"000", "001", "003", "012", "022", "023", "111", "122", "133", "222", "223", "333"}
VAL = [9.746e-07, 6.445e-07, 6.446e-07, 4.263e-07, 3.985e-10, 5.908e-08, 3.652e-11, 4.512e-11,
       1.492e-10, 1.368e-11, 1.690e-11, 6.024e-10]


def inR(a, b, c):
    return "".join(map(str, sorted((a, b, c)))) in RS


BAD = np.zeros((12, 12, 12), dtype=bool)
for a in range(12):
    for b in range(12):
        for c in range(12):
            if inR(SRC[a], SRC[b], SRC[c]):
                d = (DST[a], DST[b], DST[c])
                BAD[a, b, c] = (not inR(*d)) or d[0] == d[1] == d[2]


class State:
    def __init__(self, listdir):
        w, l = [], []
        for lab in range(12):
            ws = [int(t) for t in open(os.path.join(listdir, f"L{lab:02d}.txt")).read().split()]
            w += ws; l += [lab] * len(ws)
        self.w = np.array(w, dtype=np.int64); self.l = np.array(l, dtype=np.int64)
        self.alive = np.ones(len(w), dtype=bool)
        self.index = {(lab, x): i for i, (x, lab) in enumerate(zip(w, l))}

    def remove(self, item):
        self.alive[self.index[item]] = False

    def add(self, item):
        a, x = item
        self.index[item] = len(self.w)
        self.w = np.append(self.w, x); self.l = np.append(self.l, a)
        self.alive = np.append(self.alive, True)

    def pair_ok(self, p, q):
        (a, x), (b, y) = p, q
        xy = x & y
        m = self.alive & BAD[a, b][self.l] & ((self.w & x) == xy) & ((self.w & y) == xy)
        if m.any():
            return False
        # repeated new item p (q is in the state already when it was accepted earlier)
        if BAD[a, b, a] and (x & y) == x:
            return False
        if BAD[a, b, b] and (x & y) == y:
            return False
        return True


def main():
    listdir, conf, out = sys.argv[1:4]
    multi = "--multi" in sys.argv
    st = State(listdir)
    if "--plateau" in sys.argv:
        return run_multi(st, conf, out, int(sys.argv[sys.argv.index("--plateau") + 1]))
    if multi:
        return run_multi(st, conf, out)
    unl = defaultdict(list)
    for line in open(conf):
        parts = line.rstrip("\n").split(" | ")
        a, x = map(int, parts[0].split())
        sets = []
        for p in parts[1:]:
            sets.append({tuple(map(int, p[2:].split(":")))} if p.startswith("S ")
                        else {tuple(map(int, q.split(":"))) for q in p.split(",")})
        if sets:
            for w in set.intersection(*sets):
                unl[w].append((a, x))
    order = sorted(unl, key=lambda w: -(sum(VAL[a] for a, _ in unl[w]) - VAL[w[0]]))
    added, removed, gain = [], [], 0.0
    used_cand = set()
    for w in order:
        pot = sum(VAL[a] for a, _ in unl[w] if (a, _) not in used_cand) - VAL[w[0]]
        if pot <= 0:
            break
        if w in removed or w not in st.index or not st.alive[st.index[w]]:
            continue
        st.remove(w)
        chosen = []
        for c in sorted(unl[w], key=lambda t: -VAL[t[0]]):
            if c in used_cand or c in st.index:
                continue
            # every earlier new word is already in the state, so the vectorised scan inside
            # pair_ok also covers triples (c, d, e) of three new words
            if all(st.pair_ok(c, d) for d in chosen + added):
                st.add(c); chosen.append(c)
        net = sum(VAL[a] for a, _ in chosen) - VAL[w[0]]
        if net > 0:
            used_cand.update(chosen)
            added += chosen; removed.append(w); gain += net
        else:
            for c in chosen:
                st.alive[st.index[c]] = False
                del st.index[c]
            st.alive[st.index[w]] = True
    os.makedirs(out, exist_ok=True)
    for lab in range(12):
        ws = sorted(int(x) for x, l, al in zip(st.w, st.l, st.alive) if l == lab and al)
        open(os.path.join(out, f"L{lab:02d}.txt"), "w").write("".join(f"{x}\n" for x in ws))
    from collections import Counter
    print(f"removed {len(removed)} {dict(Counter(a for a, _ in removed))}  "
          f"added {len(added)} {dict(Counter(a for a, _ in added))}  first-order gain {gain:.3e}")


def write(st, out):
    os.makedirs(out, exist_ok=True)
    for lab in range(12):
        ws = sorted(int(x) for x, l, al in zip(st.w, st.l, st.alive) if l == lab and al)
        open(os.path.join(out, f"L{lab:02d}.txt"), "w").write("".join(f"{x}\n" for x in ws))


def run_multi(st, conf, out, plateau=None):
    from collections import Counter
    cands = []
    for line in open(conf):
        parts = line.rstrip("\n").split(" | ")
        a, x = map(int, parts[0].split())
        sets = [{tuple(map(int, p[2:].split(":")))} if p.startswith("S ")
                else {tuple(map(int, q.split(":"))) for q in p.split(",")} for p in parts[1:]]
        cands.append(((a, x), sets))
    if plateau is None:
        cands.sort(key=lambda t: -VAL[t[0][0]])
    else:
        import random
        random.Random(plateau).shuffle(cands)
    original = set(st.index)
    added, removed, gain = [], set(), 0.0
    for c, sets in cands:
        if c in st.index:
            continue
        newrem = set()
        okc = True
        for cs in sets:
            if any(w in removed or w in newrem for w in cs):
                continue
            opts = [w for w in cs if w in original]   # never remove a word added in this run
            if not opts:
                okc = False; break
            newrem.add(min(opts, key=lambda w: VAL[w[0]]))
        if not okc:
            continue
        cost = sum(VAL[w[0]] for w in newrem)
        if VAL[c[0]] < cost - 1e-18 or (plateau is None and VAL[c[0]] <= cost):
            continue
        for w in newrem:
            st.remove(w)
        if all(st.pair_ok(c, d) for d in added):
            st.add(c); added.append(c); removed |= newrem; gain += VAL[c[0]] - cost
        else:
            for w in newrem:
                st.alive[st.index[w]] = True
    write(st, out)
    print(f"removed {len(removed)} {dict(Counter(a for a, _ in removed))}  "
          f"added {len(added)} {dict(Counter(a for a, _ in added))}  first-order gain {gain:.3e}")


if __name__ == "__main__":
    main()
