import sys, ast
sys.path.insert(0, sys.argv[1])
sys.setrecursionlimit(10000)
import verify  # count() from willk30's verify.py; importing it runs no checks
d = sys.argv[2]
groups = [sorted(int(t) for t in open(f"{d}/L{i:02d}.txt").read().split()) for i in range(12)]
c = verify.count(groups)
A = {}
for line in open(sys.argv[3]):
    a, b, cc, n = map(int, line.split()); A[(a, b, cc)] = n
bad = [k for k in A if A[k] != c[k]]
print("willk30 count() vs counter A:", f"AGREE on all {len(A)}" if not bad else f"MISMATCH {bad[:5]}")
