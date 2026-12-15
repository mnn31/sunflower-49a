"""Python 3.9+. Verify the files in this directory. Run without -O."""
import sys
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import rate

if not __debug__:
    raise SystemExit("Re-run without optimization. Assertions are part of the proof.")
# Labels 0..3 are the two port bits in little-endian order.
# The second state is the complement of the right port.
EDGES = [(0, 1), (1, 1), (0, 0), (1, 0), (2, 0), (0, 2), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3), (2, 1)]
GOOD = set(['000', '001', '003', '012', '022', '023', '111', '122', '133', '222', '223', '333'])

def words(name,bits):
    a = list(map(int,Path(name+'.txt').read_text().split()))
    assert a and a==sorted(set(a)) and min(a)>=0 and max(a)<1<<bits, name
    return a

def inputs():
    base = words('base',26)
    removed, added = set(words('removed',26)), set(words('added',26))
    assert len(removed)==len(added)==95
    assert not removed.intersection(base) and added.issubset(base)
    original = sorted((set(base)-added) | removed)
    raw = Path('gupta-extras.txt').read_bytes()
    assert sha256(raw).hexdigest() == '8f04ebe718a61d16f8fac2f4f92d5ac20560ce4212dae10e22193121686b084e'
    extras = {int(line.split()[0]) for line in raw.splitlines() if line and not line.startswith(b'#')}
    assert len(extras)==864 and removed <= extras <= set(original)
    assert len(set(original)-extras)==104866
    stream = ''.join(str(x)+'\n' for x in original).encode('ascii')
    assert sha256(stream).hexdigest()=='6768593ba964988b6c44ff87ea41191a12249ab9855b91332ba8c25a45cd8c64'
    return [[x>>2 for x in base if x%4==i] for i in range(4)] + [
        words('edge-20',24),
        words('edge-02',24),
        words('edge-22',24),
        words('edge-23',24),
        words('edge-30',24),
        words('edge-32',24),
        words('edge-33',24),
        words('edge-21',24)]

def count(groups, bits=24):
    # 0 means no suffix. 1 means the empty word at depth zero.
    children = [None,None]
    nodes = {}
    def build(xs,n):
        if not xs:
            return 0
        if n==0:
            assert xs==[0]
            return 1
        half = [[],[]]
        for x in xs:
            half[x&1].append(x>>1)
        key = tuple(build(part,n-1) for part in half)
        if key not in nodes:
            nodes[key] = len(children)
            children.append(key)
        return nodes[key]
    roots = [build(g,bits) for g in groups]
    def ordered(a,b,c):
        # The predicate is symmetric. Permuting inputs does not divide the count.
        if 0 in (a,b,c):
            return 0
        return visit(*sorted((a,b,c)))
    @lru_cache(None)
    def visit(a,b,c):
        if a==1:
            assert b==c==1
            return 1
        x,X = children[a]
        y,Y = children[b]
        z,Z = children[c]
        return (ordered(x,y,z) + ordered(X,y,z) + ordered(x,Y,z)
                + ordered(x,y,Z) + ordered(X,Y,Z))
    return {ijk:ordered(*(roots[i] for i in ijk)) for ijk in product(range(len(groups)),repeat=3)}

def name(t):
    return ''.join(map(str,sorted(t)))

def invariant(sizes,C):
    # Enumerate every ordered edge triple. State order is ignored only in the invariant.
    reachable = {name(t) for t in product([0,1],repeat=3) if sum(t)!=2}
    assert reachable<=GOOD
    admitted = 0
    for labels,n in C.items():
        src,dst = zip(*(EDGES[i] for i in labels))
        if n==0 or name(src) not in GOOD:
            continue
        admitted += 1
        assert name(dst) in GOOD, (labels,src,dst,n)
        if len(set(dst))==1:
            assert len(set(labels))==1 and n==sizes[labels[0]], (labels,src,dst,n)
    assert {name(t) for t in product([0,1],repeat=3) if sum(t)!=1} & GOOD == {'000','111'}
    print('invariant passed for',admitted,'admissible ordered edge triples')

def dynamic(sizes,C):
    # Second argument. Count all labeled walks and all equal-intersection triples
    # of walks, including repetitions. Their difference has recurrence order <=68.
    walks = [1,1,0,0]
    triples = {t:1 for t in product([0,1],repeat=3) if sum(t)!=2}
    trans = [(*zip(*(EDGES[x] for x in lab)),v) for lab,v in C.items() if v]
    for k in range(69):
        good = sum(v for t,v in triples.items() if max(t)<2 and sum(t)!=1)
        assert good==sum(walks[:2]), (k,good,walks)
        if k in (1,2,3,4):
            print('k',k,'accepted paths = equal-intersection triples =',good)
        new = [0]*4
        for (i,j),s in zip(EDGES,sizes):
            new[j] += walks[i]*s
        nxt = Counter()
        for t,u,v in trans:
            nxt[u] += triples.get(t,0)*v
        walks,triples = new,nxt
    print('walk and ordered triple counts agree at k=0 through 68')

def controls(sizes,C):
    g = [[1,2,4],[0,3,5,7],[1,4,5,6]]
    c = count(g,3)
    for (i,j,k),v in c.items():
        assert v==sum((x&y)==(y&z)==(x&z) for x,y,z in product(g[i],g[j],g[k]))
    assert c[0,0,0]==9
    bad = dict(C)
    bad[11,11,11] += 6
    for method in (invariant,dynamic):
        try:
            method(sizes,bad)
        except AssertionError:
            continue
        raise RuntimeError('missed planted nonconstant triples')
    print('tiny brute force and both rejection tests passed')

def main():
    groups = inputs()
    sizes = list(map(len,groups))
    assert sizes==[16048, 26497, 26497, 36688, 2635, 18, 10457, 9088, 10, 29869, 26497, 20]
    C = count(groups)
    assert len(C)==1728
    lines = ['%d %d %d %d'%(*idx,v) for idx,v in C.items()]
    assert lines==Path('counts.txt').read_text().splitlines()
    if len(sys.argv)>1:
        assert lines==Path(sys.argv[1]).read_text().splitlines()
        print('all 1728 ordered counts match the fresh high-bit enumeration')
    invariant(sizes,C)
    dynamic(sizes,C)
    controls(sizes,C)
    M = [[0]*4 for _ in range(4)]
    for (i,j),s in zip(EDGES,sizes):
        M[i][j]+=s
    assert rate.floor_rate(M,10**15)==1570595149478801
    rate.report(M)
    print('PASS')
if __name__=='__main__':
    main()
