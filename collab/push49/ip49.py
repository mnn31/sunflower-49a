#!/usr/bin/env python3
"""Integer-programming baseline for the exchange problem (comparison only; the p-bit sampler
is the search engine). usage: python3 -I ip49.py VARS HYP SENS TIME_LIMIT [OUT]

max sum_v h_v s_v  subject to  sum_{u in H} s_u <= |H| - 1 for every hyperedge H,  s in {0,1}.
h_v as in pbit49 (first-order value, 1e-12 units). Variables in no hyperedge keep their current
value. Reports the first-order gain relative to the current automaton (existing on, candidates
off), the same objective pbit49 reports, and writes "+ i a x" / "- i a x" lines to OUT."""
import sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix


def main(a):
    vars_, hyp, sens, tl = a[1], a[2], a[3], float(a[4])
    out = a[5] if len(a) > 5 else None
    S = {}
    for l in open(sens):
        i, b, v = l.split(); S[int(i), int(b)] = float(v) * 1e12
    V = [tuple(map(int, l.split())) for l in open(vars_)]
    H = [tuple(map(int, l.split())) for l in open(hyp) if l.strip()]
    used = sorted({u for h in H for u in h})
    idx = {u: k for k, u in enumerate(used)}
    h = np.array([S[V[u][1], V[u][2]] for u in used])
    rows, cols = [], []
    for r, e in enumerate(H):
        for u in e:
            rows.append(r); cols.append(idx[u])
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(H), len(used)))
    ub = np.array([len(e) - 1 for e in H], dtype=float)
    t0 = time.time()
    res = milp(-h, constraints=LinearConstraint(A, -np.inf, ub), integrality=np.ones(len(used)),
               bounds=Bounds(0, 1), options={"time_limit": tl, "disp": False, "mip_rel_gap": 1e-9})
    dt = time.time() - t0
    if res.x is None:
        print(f"ip: no solution ({res.message}) in {dt:.0f} s"); return 1
    s = np.round(res.x).astype(int)
    assert (A @ s <= ub + 1e-9).all()
    cur = np.array([1 - V[u][4] for u in used])
    gain = float(h @ s - h @ cur)
    add = [(V[u][1], V[u][2], V[u][3]) for k, u in enumerate(used) if V[u][4] and s[k]]
    rem = [(V[u][1], V[u][2], V[u][3]) for k, u in enumerate(used) if not V[u][4] and not s[k]]
    bound = -res.mip_dual_bound - float(h @ cur) if getattr(res, "mip_dual_bound", None) is not None else float("nan")
    print(f"ip: status {res.status} ({res.message.strip()}), {dt:.0f} s, first-order gain {gain:.6g} e-12, "
          f"dual bound on gain {bound:.6g}, added {len(add)}, removed {len(rem)}")
    if out:
        with open(out, "w") as f:
            for t in add: f.write("+ %d %d %d\n" % t)
            for t in rem: f.write("- %d %d %d\n" % t)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
