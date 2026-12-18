import sys
sys.path.insert(0, "/home/user/sunflower-49a/collab/push49")
from autedit import read, write
inp, out, j = sys.argv[1], sys.argv[2], int(sys.argv[3]); Q = set(map(int, sys.argv[4].split(",")))
n, R, E = read(inp); N = n
for (i, a), W in list(E.items()):
    if i == j: E[N, a] = list(W)
for i in Q:
    if (i, j) in E: E[i, N] = E.pop((i, j))
write(out, n + 1, R, E)
