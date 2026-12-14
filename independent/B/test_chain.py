"""Brute-force test of the chain lemma on small P-families and on the K5 75-set family."""
import random, sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from brute import P
from chain import *
random.seed(7)

def chkP(L):
    open("tmp_chain.txt","w").write("".join(f"{x}\n" for x in L))
    return subprocess.run(["./chk","tmp_chain.txt"],capture_output=True).returncode == 0

def greedyP(n, tries):
    L = []
    for _ in range(tries):
        x = random.getrandbits(n)
        if x not in L and P(L + [x]): L.append(x)
    return L

ok = bad = 0
for it in range(60):
    n = random.randint(5, 8)
    L = greedyP(n, 80)
    lp, rp = random.sample(range(n), 2)
    B = (L, n, lp, rp)
    N = port_counts(B)
    for k in (1, 2, 3):
        C = chain(B, k)
        sizes_ok = (len(C[0]) == predicted(N, k)) and (len(set(C[0])) == len(C[0])) and C[1] == (n-2)*k + 2
        Pok = P(C[0]) if len(C[0]) <= 60 else chkP(C[0])
        if sizes_ok and Pok: ok += 1
        else: bad += 1; print("FAIL", L, n, lp, rp, k, len(C[0]), predicted(N, k), Pok)
print("random P-families: chains ok", ok, "bad", bad)

# K5 family
F, E = k5_family()
print("K5 family size", len(F), "P:", P(F))
B = (F, 10, 0, 1)
N = port_counts(B); print("K5 port counts", N, "M =", transfer(N))
for k in (1, 2, 3):
    C = chain(B, k)
    print(f"K5 chain k={k}: points={C[1]} size={len(C[0])} predicted={predicted(N,k)} distinct={len(set(C[0]))==len(C[0])} P={chkP(C[0])}")
# all port choices give the same matrix
Ms = set()
for a in range(10):
    for b in range(10):
        if a != b: Ms.add(str(transfer(port_counts((F,10,a,b)))))
print("K5 matrices over all port pairs:", Ms)

# Necessity: sunflower-free but NOT antichain blocks can give non-sunflower-free chains / wrong counts
found = 0
for it in range(4000):
    n = random.randint(4, 6)
    L = []
    for _ in range(40):
        x = random.getrandbits(n)
        if x in L: continue
        # sunflower-free (distinct triples only), containments allowed
        cand = L + [x]
        good = True
        for i in range(len(cand)):
            for j in range(i+1, len(cand)):
                for k2 in range(j+1, len(cand)):
                    A,Bq,Cq = cand[i],cand[j],cand[k2]
                    if A&Bq == A&Cq == Bq&Cq: good = False
        if good: L.append(x)
    lp, rp = random.sample(range(n), 2)
    Bk = (L, n, lp, rp)
    C = chain(Bk, 2)
    S = C[0]
    sf = True
    Sset = sorted(set(S))
    if len(Sset) != len(S): sf = False; why = "count overcounts (non-injective)"
    else:
        for i in range(len(S)):
            for j in range(i+1, len(S)):
                for k2 in range(j+1, len(S)):
                    if S[i]&S[j] == S[i]&S[k2] == S[j]&S[k2]: sf = False; why = "3-sunflower in 2-chain"; break
                if not sf: break
            if not sf: break
    if not sf:
        print("Counterexample (sunflower-free, not antichain):", L, "n", n, "ports", lp, rp, "->", why)
        found += 1
        if found >= 2: break
print("non-antichain counterexamples found:", found)
