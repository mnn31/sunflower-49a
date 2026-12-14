"""File format, port recount and negative-control families for the real block."""
import re, random, sys
raw = open("../input/block_masks.txt", "rb").read()
lines = raw.split(b"\n")
assert lines[-1] == b"", "no trailing newline / extra data"
lines = lines[:-1]
assert all(re.fullmatch(rb"0|[1-9][0-9]*", l) for l in lines), "bad line format"
L = [int(l) for l in lines]
print("lines", len(L), "distinct", len(set(L)), "all < 2^26", all(0 <= x < 1 << 26 for x in L))
used = 0
for x in L: used |= x
print("points used: all 26:", used == (1 << 26) - 1)
N = {}
for x in L:
    k = (x & 1, (x >> 1) & 1); N[k] = N.get(k, 0) + 1
print("port counts (bit0,bit1):", dict(sorted(N.items())))
random.seed(3)
S = set(L)
def write(name, fam):
    open(name, "w").write("".join(f"{x}\n" for x in fam))
# control 1: superset of a member
while True:
    A = random.choice(L); free = [i for i in range(26) if not (A >> i) & 1]
    C = A | (1 << random.choice(free))
    if C not in S: break
write("ctl_superset.txt", L + [C]); print("ctl_superset adds", C, "superset of", A)
# control 2: complete a sunflower with two members, avoiding any containment if possible
found = None
for _ in range(200000):
    A, B = random.sample(L, 2)
    K = A & B; out = ((1 << 26) - 1) & ~(A | B)
    if not out: continue
    bits = [i for i in range(26) if (out >> i) & 1]
    random.shuffle(bits)
    for r in range(1, len(bits) + 1):
        C = K | sum(1 << i for i in bits[:r])
        if C in S: continue
        if any((C & X) == C or (C & X) == X for X in L): continue
        found = (A, B, C); break
    if found: break
if found:
    A, B, C = found
    assert (A & B) == (A & C) == (B & C)
    write("ctl_sunflower.txt", L + [C]); print("ctl_sunflower: C =", C, "with", A, B, "(C incomparable with all members)")
else:
    print("no incomparable sunflower completion found")
write("ctl_dup.txt", L + [L[12345]])
