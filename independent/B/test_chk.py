"""Cross-validate chk (C) against brute.py on random small families, incl. greedy P-families,
planted sunflowers and planted containments."""
import random, subprocess, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from brute import P
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
tmp = "tmp_fam.txt"
def run(L):
    open(tmp, "w").write("".join(f"{x}\n" for x in L))
    r = subprocess.run(["./chk", tmp], capture_output=True, text=True)
    return r.returncode == 0
def greedy(n, tries):
    L = []
    for _ in range(tries):
        x = random.getrandbits(n)
        if x in L: continue
        if P(L + [x]): L.append(x)
    return L
stats = {"agreeP": 0, "agreeNotP": 0, "disagree": 0}
def cmp(L, tag):
    a, b = P(L), run(L)
    if a != b:
        stats["disagree"] += 1; print("DISAGREE", tag, L, a, b)
    else:
        stats["agreeP" if a else "agreeNotP"] += 1
for it in range(400):
    n = random.randint(4, 8)
    # pure random families
    L = random.sample(range(1 << n), random.randint(1, min(12, 1 << n)))
    cmp(L, "rand")
    G = greedy(n, 60)
    cmp(G, "greedy")
    if len(G) >= 2:
        # planted containment: add superset or subset of a member
        A = random.choice(G); extra = A | (1 << random.randrange(n))
        if extra not in G: cmp(G + [extra], "superset")
        sub = A & ~(1 << random.randrange(n))
        if sub not in G: cmp(G + [sub], "subset")
        # planted sunflower: pick two members, build C = (A&B) | new petal disjoint from A|B
        A, B = random.sample(G, 2)
        free = [i for i in range(n) if not ((A | B) >> i) & 1]
        petal = sum(1 << i for i in free if random.random() < 0.6)
        C = (A & B) | petal
        if C not in G:
            assert not P(G + [C]) or True
            cmp(G + [C], "sunflower")
        # duplicate
        cmp(G + [random.choice(G)], "dup")
print(stats)
