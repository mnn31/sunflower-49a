"""Build k-fold opposite-port chains explicitly and compare with the transfer formulas.

explicit_chain.py NBITS LP RP MASKFILE K OUTFILE
Writes the explicit chain family (as a list, with multiplicity) to OUTFILE and prints
its length and its predicted values (members 1^T M^k 1, predicted triple count from T).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import analyze


def chain(fam, nb, lp, rp, k):
    others = [b for b in range(nb) if b not in (lp, rp)]
    m = len(others)

    def piece(x, i):
        # block i (0-based): non-port coords go to 1 + i*m + j ; outer left port -> 0 ; outer right -> 1 + k*m
        y = 0
        for j, b in enumerate(others):
            if (x >> b) & 1:
                y |= 1 << (1 + i * m + j)
        if i == 0 and (x >> lp) & 1:
            y |= 1
        if i == k - 1 and (x >> rp) & 1:
            y |= 1 << (1 + k * m)
        return y

    cur = [(piece(x, 0), (x >> rp) & 1) for x in fam]
    for i in range(1, k):
        nxt = []
        for (s, r) in cur:
            for x in fam:
                if ((x >> lp) & 1) != r:
                    nxt.append((s | piece(x, i), (x >> rp) & 1))
        cur = nxt
    return [s for s, _ in cur], k * m + 2


if __name__ == '__main__':
    nb, lp, rp, path, k, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), sys.argv[6]
    fam = [int(x) for x in open(path).read().split()]
    ch, n = chain(fam, nb, lp, rp, k)
    with open(out, 'w') as f:
        f.write('\n'.join(map(str, ch)) + '\n')
    r = analyze.run_c(nb, lp, rp, path)
    print('chain_points', n, 'chain_len', len(ch), 'pred_members', analyze.chain_members(r['N'], k),
          'pred_triples', analyze.chain_triples(r['T'], k))
