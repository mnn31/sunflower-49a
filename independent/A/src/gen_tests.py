"""Generate small test families into ../tests/ ."""
import random, os, itertools

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tests')
os.makedirs(OUT, exist_ok=True)


def is_ie(a, b, c):
    return (a & b) == (a & c) == (b & c)


def strong_ok_with(fam, x):
    # would fam + [x] be strongly SF (incl. antichain, distinct)?
    for a in fam:
        if a == x or a & x == a or a & x == x:
            return False
    for a, b in itertools.combinations(fam, 2):
        if is_ie(a, b, x):
            return False
    return True


def greedy(nb, tries, rng, weights=None):
    fam = []
    for _ in range(tries):
        x = rng.getrandbits(nb)
        if weights is not None:
            k = rng.choice(weights)
            x = sum(1 << i for i in rng.sample(range(nb), k))
        if strong_ok_with(fam, x):
            fam.append(x)
    return fam


def write(name, fam):
    with open(os.path.join(OUT, name), 'w') as f:
        f.write('\n'.join(map(str, fam)) + '\n')


rng = random.Random(20261214)
# pure random families (generally not SF)
for i in range(4):
    nb = 8 + i
    write(f'rand{i}.txt', sorted(set(rng.getrandbits(nb) for _ in range(40 + 10 * i))))
# greedy strongly SF antichains
for i in range(6):
    nb = 7 + i % 4
    fam = greedy(nb, 3000, rng, weights=[nb // 2, nb // 2 + 1, nb // 2 - 1])
    write(f'sf{i}_nb{nb}.txt', fam)
    # planted sunflower: two members a,b, add c = (a&b) | x with x disjoint from a|b, nonempty
    done = False
    for a, b in itertools.combinations(fam, 2):
        free = ((1 << nb) - 1) & ~(a | b)
        if free:
            x = free & -free
            c = (a & b) | x
            if c not in fam and c != a and c != b:
                write(f'sf{i}_nb{nb}_plant_sunflower.txt', fam + [c])
                done = True
                break
    # planted containment: superset of a member
    for a in fam:
        free = ((1 << nb) - 1) & ~a
        if free:
            c = a | (free & -free)
            if c not in fam:
                write(f'sf{i}_nb{nb}_plant_superset.txt', fam + [c])
                break
    write(f'sf{i}_nb{nb}_dup.txt', fam + [fam[len(fam) // 2]])

# K5 family of [Cla2026]: points = edges of K5
edges = list(itertools.combinations(range(5), 2))
eid = {e: i for i, e in enumerate(edges)}


def mask(es):
    return sum(1 << eid[tuple(sorted(e))] for e in es)


fam = set()
for v in range(5):
    fam.add(mask([e for e in edges if v in e]))  # stars K_{1,4}
for S in itertools.combinations(range(5), 2):
    fam.add(mask([e for e in edges if (e[0] in S) != (e[1] in S)]))  # K_{2,3}
full = (1 << 10) - 1
# chairs: tree with degree sequence 3,2,1,1,1 -- centre c with neighbours x,y,z, plus edge x-w
for c in range(5):
    for x in range(5):
        if x == c:
            continue
        others = [t for t in range(5) if t not in (c, x)]
        for w in others:
            yz = [t for t in others if t != w]
            chair = mask([(c, x), (c, yz[0]), (c, yz[1]), (x, w)])
            fam.add(full & ~chair)
fam = sorted(fam)
assert len(fam) == 75, len(fam)
write('k5.txt', fam)
print('wrote tests; k5 size', len(fam))
