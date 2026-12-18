#!/bin/sh
# Negative controls for verify49.sh. usage: sh neg49.sh AUT CERT.json WORK
# Each tampered input must make verify49.sh fail; the true input must pass.
set -u
AUT=$1; CERT=$2; W=$3; H=$(cd "$(dirname "$0")" && pwd)
rm -rf "$W"; mkdir -p "$W"
python3 -I - "$AUT" "$CERT" "$W" <<'PY'
import sys, json, random
aut, cert, W = sys.argv[1:4]
tok = list(map(int, open(aut).read().split())); p = 0
n, nt = tok[0], tok[1]; p = 2
R = [tuple(tok[p + 3 * t:p + 3 * t + 3]) for t in range(nt)]; p += 3 * nt
ne = tok[p]; p += 1; E = {}
for _ in range(ne):
    i, a, c = tok[p:p + 3]; p += 3; E[i, a] = tok[p:p + c]; p += c
def write(name, R, E):
    with open(f"{W}/{name}.txt", "w") as f:
        f.write(f"{n}\n{len(R)}\n" + "".join("%d %d %d\n" % t for t in R))
        es = [k for k in E if E[k]]
        f.write(f"{len(es)}\n" + "".join(f"{i} {a} {len(E[i,a])} " + " ".join(map(str, E[i, a])) + "\n" for i, a in es))
rnd = random.Random(49)
# T1: a word of edge 0 -> 1 copied onto edge 0 -> 0 (same word on two edges out of state 0)
E1 = {k: v[:] for k, v in E.items()}; w = [x for x in E[0, 1] if x not in E1[0, 0]][0]; E1[0, 0].append(w); write("T1_copied_word", R, E1)
# T2: flip the top bit of the first word on edge 0 -> 0
E2 = {k: v[:] for k, v in E.items()}; x = E2[0, 0][0] ^ (1 << 14)
if x in E2[0, 0]: x = E2[0, 0][0] ^ (1 << 13)
E2[0, 0][0] = x; write("T2_flipped_bit", R, E2)
# T3: drop the reachable triple (0,1,2) and its permutations from the relation
import itertools; drop = set(itertools.permutations((0, 1, 2)))
write("T3_dropped_triple", [t for t in R if t not in drop], E)
# T4: put the end triple (0,1,1) and its permutations into the relation
write("T4_end_triple", R + [(0, 1, 1), (1, 0, 1), (1, 1, 0)], E)
# T5: one word repeated inside a list
E5 = {k: v[:] for k, v in E.items()}; E5[8, 2].append(E5[8, 2][0]); write("T5_repeated_word", R, E5)
write("true", R, E)
C = json.load(open(cert)); C["bound_num"] += 1; json.dump(C, open(f"{W}/bound_plus1.json", "w"))
C = json.load(open(cert)); C["subEig"][3] += 10 ** 6; json.dump(C, open(f"{W}/subeig_bumped.json", "w"))
PY
for t in T1_copied_word T2_flipped_bit T3_dropped_triple T4_end_triple T5_repeated_word; do
  if sh "$H/verify49.sh" "$W/$t.txt" "$CERT" "$W/b_$t" > "$W/$t.log" 2>&1; then echo "NOT REJECTED: $t"; else echo "rejected: $t ($(grep -m1 -E 'violations|repeated|CERT|error|differ' "$W/$t.log" | cut -c1-110))"; fi
done
for c in bound_plus1 subeig_bumped; do
  if sh "$H/verify49.sh" "$W/true.txt" "$W/$c.json" "$W/b_$c" > "$W/$c.log" 2>&1; then echo "NOT REJECTED: $c"; else echo "rejected: $c ($(grep -m1 -E 'sub-eigenvector' "$W/$c.log" | cut -c1-110))"; fi
done
sh "$H/verify49.sh" "$W/true.txt" "$CERT" "$W/b_true" > "$W/true.log" 2>&1 && echo "true data: $(tail -1 "$W/true.log")"
