"""Gluing operation (opposite ports) and chain construction, written from LEMMA.md.
A ported family is (sets, n, lp, rp): sets = list of int masks on points 0..n-1, lp != rp ports."""
import itertools

def compress(mask, drop):
    """remove bit 'drop' and shift higher bits down"""
    lo = mask & ((1 << drop) - 1)
    hi = mask >> (drop + 1)
    return lo | (hi << drop)

def newindex(i, drop):
    assert i != drop
    return i if i < drop else i - 1

def glue(F, G):
    """Join F's right port to G's left port: keep pairs (A,B) with exactly one of
    rp_F in A, lp_G in B; delete both ports. Result ground: (n-1)+(m-1) points,
    F-part first (indices 0..n-2), then G-part."""
    Fs, n, lpF, rpF = F
    Gs, m, lpG, rpG = G
    out = []
    for A in Fs:
        a = (A >> rpF) & 1
        Ac = compress(A, rpF)
        for B in Gs:
            b = (B >> lpG) & 1
            if a + b == 1:
                out.append(Ac | (compress(B, lpG) << (n - 1)))
    return (out, n + m - 2, newindex(lpF, rpF), (n - 1) + newindex(rpG, lpG))

def chain(block, k):
    C = block
    for _ in range(k - 1):
        C = glue(C, block)
    return C

def port_counts(F):
    Fs, n, lp, rp = F
    N = {(0,0):0,(0,1):0,(1,0):0,(1,1):0}
    for A in Fs:
        N[((A >> lp) & 1, (A >> rp) & 1)] += 1
    return N

def transfer(N):
    """M = [[N10, N00], [N11, N01]] (LEMMA.md); total of k-chain = 1^T M^k 1."""
    return [[N[(1,0)], N[(0,0)]], [N[(1,1)], N[(0,1)]]]

def matmul(X, Y):
    return [[sum(X[i][t]*Y[t][j] for t in range(2)) for j in range(2)] for i in range(2)]

def predicted(N, k):
    M = transfer(N); P = [[1,0],[0,1]]
    for _ in range(k): P = matmul(P, M)
    return sum(map(sum, P))

def k5_family():
    V = range(5)
    E = list(itertools.combinations(V, 2)); idx = {e: i for i, e in enumerate(E)}
    def m(edges): return sum(1 << idx[tuple(sorted(e))] for e in edges)
    fam = set()
    for v in V:  # stars K_{1,4}
        fam.add(m([(v, u) for u in V if u != v]))
    for S in itertools.combinations(V, 2):  # K_{2,3}
        T = [u for u in V if u not in S]
        fam.add(m([(s, t) for s in S for t in T]))
    full = (1 << 10) - 1
    chairs = set()
    for c in V:
        for u in V:
            if u == c: continue
            rest = [w for w in V if w not in (c, u)]
            for w in rest:
                others = [x for x in rest if x != w]
                chairs.add(m([(c, u), (u, w)] + [(c, x) for x in others]))
    assert len(chairs) == 60
    for ch in chairs: fam.add(full ^ ch)
    return sorted(fam), E
