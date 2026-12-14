import random, sys
fam = [int(x) for x in open(sys.argv[1]).read().split()]
S = set(fam); full = (1 << 26) - 1
rng = random.Random(7)
lines = open(sys.argv[1]).read().splitlines()
# 1 superset
while True:
    a = rng.choice(fam); free = [b for b in range(26) if not (a >> b) & 1]
    c = a | (1 << rng.choice(free))
    if c not in S: break
open('neg/superset.txt', 'w').write('\n'.join(lines + [str(c)]) + '\n'); print('superset of', a, '->', c)
# 2 sunflower completion, chosen incomparable to every member
tries = 0
while True:
    tries += 1
    a, b = rng.sample(fam, 2); free = full & ~(a | b)
    if not free: continue
    bits = [i for i in range(26) if (free >> i) & 1]
    x = sum(1 << i for i in rng.sample(bits, rng.randint(1, len(bits))))
    c = (a & b) | x
    if c in S: continue
    if any((m & c) == m or (m & c) == c for m in fam): continue
    break
assert (a & b) == (a & c) == (b & c) and len({a, b, c}) == 3
open('neg/sunflower.txt', 'w').write('\n'.join(lines + [str(c)]) + '\n'); print('sunflower', a, b, c, 'tries', tries)
# 3 duplicate
d = lines[rng.randrange(len(lines))]
open('neg/dup.txt', 'w').write('\n'.join(lines + [d]) + '\n'); print('dup', d)
# independent port count, plain python
N = [[0,0],[0,0]]
for m in fam: N[m & 1][(m >> 1) & 1] += 1
print('python port counts', N, 'distinct', len(S), 'max', max(fam), 'min', min(fam), 'lt2^26', max(fam) < 2**26)
