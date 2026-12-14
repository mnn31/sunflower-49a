"""Driver: run sfcheck (or the brute-force reference) and derive all verdicts with Python ints.

analyze.py run  NBITS LP RP MASKFILE [KMAX]   -> uses compiled ../bin/sfcheck
analyze.py brute NBITS LP RP MASKFILE [KMAX]  -> pure-Python O(n^3) reference
analyze.py compare NBITS LP RP MASKFILE [KMAX] -> both, assert identical raw outputs
"""
import subprocess, sys, os, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, '..', 'bin', 'sfcheck')
ADM = [p for p in range(8) if bin(p).count('1') != 2]  # admissible 3-bit patterns


def run_c(nb, lp, rp, path):
    with open(path) as f:
        out = subprocess.run([BIN, str(nb), str(lp), str(rp)], stdin=f, capture_output=True, text=True, check=False).stdout
    r = {}
    for line in out.splitlines():
        t = line.split()
        if t[0] == 'lines':
            r['lines'], r['distinct'], r['max'], r['range_ok'], r['nonnumeric'] = int(t[2-1]), int(t[4-1]), int(t[6-1]), int(t[8-1]), int(t[10-1])
        elif t[0] == 'N00':
            r['N'] = [[int(t[1]), int(t[3])], [int(t[5]), int(t[7])]]
        elif t[0] == 'P':
            r['P'] = int(t[1])
        elif t[0] == 'T':
            vals = list(map(int, t[1:]))
            r['T'] = [vals[8*a:8*a+8] for a in range(8)]
    return r


def brute(nb, lp, rp, path):
    v = [int(x) for x in open(path).read().split()]
    r = {'lines': len(v), 'distinct': len(set(v)), 'max': max(v), 'range_ok': int(all(x >> nb == 0 for x in v)), 'nonnumeric': 0}
    N = [[0, 0], [0, 0]]
    for x in v:
        N[(x >> lp) & 1][(x >> rp) & 1] += 1
    r['N'] = N
    r['P'] = sum(1 for x in v for y in v if x & y == x)
    full = (1 << nb) - 1
    rest = full & ~(1 << lp) & ~(1 << rp)
    T = [[0]*8 for _ in range(8)]
    for a in v:
        for b in v:
            ab = a & b
            for c in v:
                # admissible on 'rest' iff pairwise intersections agree there
                if (ab & rest) == (a & c & rest) == (b & c & rest):
                    pl = ((a >> lp) & 1) | (((b >> lp) & 1) << 1) | (((c >> lp) & 1) << 2)
                    pr = ((a >> rp) & 1) | (((b >> rp) & 1) << 1) | (((c >> rp) & 1) << 2)
                    T[pl][pr] += 1
    r['T'] = T
    return r


def chain_members(N, k):
    # direct sum over port sequences: l_{i+1} = 1 - r_i
    vec = {r: sum(N[l][r] for l in (0, 1)) for r in (0, 1)}  # after block 1, indexed by r_1
    for _ in range(k - 1):
        vec = {r2: sum(vec[r1] * N[1 - r1][r2] for r1 in (0, 1)) for r2 in (0, 1)}
    return vec[0] + vec[1]


def mat_formula(N, k):
    M = [[N[0][1], N[0][0]], [N[1][1], N[1][0]]]  # M = N J
    P = [[1, 0], [0, 1]]
    for _ in range(k):
        P = [[sum(P[i][t]*M[t][j] for t in range(2)) for j in range(2)] for i in range(2)]
    return sum(P[i][j] for i in range(2) for j in range(2))


def chain_triples(T, k):
    # vector indexed by pr of last block; first block pl admissible
    vec = [sum(T[pl][pr] for pl in ADM) for pr in range(8)]
    for _ in range(k - 1):
        vec = [sum(vec[pr] * T[7 ^ pr][pr2] for pr in range(8)) for pr2 in range(8)]
    return sum(vec[pr] for pr in ADM)


def verdict(r, kmax=4):
    m = r['lines']
    TS = sum(r['T'][a][b] for a in ADM for b in ADM)
    out = dict(lines=m, distinct=r['distinct'], max=r['max'], range_ok=r['range_ok'], N=r['N'], P=r['P'], TS=TS)
    out['distinct_ok'] = (r['distinct'] == m)
    out['antichain_ok'] = (r['P'] == m) and out['distinct_ok']
    out['strongSF_ok'] = (TS == m)
    if out['distinct_ok']:
        proper = r['P'] - m
        rem = TS - m - 3 * proper
        out['proper_containments'] = proper
        out['sunflowers_unordered_x6'] = rem
    chains = []
    for k in range(1, kmax + 1):
        L = chain_members(r['N'], k)
        assert L == mat_formula(r['N'], k)
        C = chain_triples(r['T'], k)
        chains.append((k, L, C, C == L))
    out['chains'] = chains
    return out


def main():
    mode, nb, lp, rp, path = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    kmax = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    if mode == 'run':
        r = run_c(nb, lp, rp, path)
    elif mode == 'brute':
        r = brute(nb, lp, rp, path)
    else:
        r = run_c(nb, lp, rp, path)
        b = brute(nb, lp, rp, path)
        same = all(r[k] == b[k] for k in ('lines', 'distinct', 'max', 'range_ok', 'N', 'P', 'T'))
        print('COMPARE', 'IDENTICAL' if same else 'MISMATCH')
        if not same:
            for k in ('lines', 'distinct', 'max', 'range_ok', 'N', 'P', 'T'):
                if r[k] != b[k]:
                    print(' diff', k, r[k], b[k])
            sys.exit(1)
    v = verdict(r, kmax)
    for k, val in v.items():
        print(k, val)


if __name__ == '__main__':
    main()
