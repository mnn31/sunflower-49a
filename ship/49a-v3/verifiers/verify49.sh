#!/bin/sh
# Full replay of a 49a automaton certificate with our tools.
# usage: sh verify49.sh AUT CERT.json [BUILD_DIR]
# 1. three counters (cnt49 pairwise ternary, cnt49b definition loop, indep/count_indep written
#    separately) must give identical counts for all ordered edge triples;
# 2. rel49.py: relation symmetric, all diagonals, start triples in, no (0,1,1) triple, layer
#    condition with 0 violations;
# 3. cert49.py --check: integer sub-eigenvector, start-up cover, rate inequality, Sturm count.
set -eu
AUT=$1; CERT=$2; H=$(cd "$(dirname "$0")" && pwd); T=${3:-$(mktemp -d)}
mkdir -p "$T"
cc -O3 -march=native -o "$T/cnt49" "$H/cnt49.c"
cc -O3 -march=native -o "$T/cnt49b" "$H/cnt49b.c"
cc -std=c11 -O3 -march=native -o "$T/ci" "$H/indep/count_indep.c"
"$T/cnt49" "$AUT" > "$T/c1.txt"
"$T/cnt49b" "$AUT" > "$T/c2.txt"
"$T/ci" "$AUT" > "$T/c3.txt"
cmp "$T/c1.txt" "$T/c2.txt" && cmp "$T/c1.txt" "$T/c3.txt"
echo "counts: three counters agree on $(wc -l < "$T/c1.txt") ordered edge triples (sha256 $(sha256sum < "$T/c1.txt" | cut -c1-16)...)"
python3 -I "$H/rel49.py" "$AUT" "$T/c1.txt"
python3 -I "$H/cert49.py" "$AUT" --check "$CERT"
echo "VERIFY OK"
