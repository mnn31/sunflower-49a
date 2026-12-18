import sys
sys.path.insert(0, "/home/user/sunflower-49a/collab/push49")
from autedit import read, write
# msplit IN OUT j "q1,q2;q3" : each group of sources gets its own new copy of state j
inp, out, j = sys.argv[1], sys.argv[2], int(sys.argv[3]); groups = [list(map(int, g.split(","))) for g in sys.argv[4].split(";")]
n, R, E = read(inp); N = n
for g in groups:
    for (i, a), W in list(E.items()):
        if i == j: E[N, a] = list(W)
    for i in g:
        if (i, j) in E: E[i, N] = E.pop((i, j))
    N += 1
write(out, N, R, E)
