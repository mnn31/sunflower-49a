#!/bin/sh
# Negative controls: each must make proof.py print RESULT: FAIL.
# Usage: sh negative.sh SPEC LISTDIR WORKDIR PROOF_PY [Q [R]]
# Q: the claimed 15-digit floor of the rate (default: willk30's value, as in proof.py).
set -u
SPEC=$1; LD=$2; WD=$3; PROOF=$4; Q=${5:-1.570595149478801}; R=${6:-45}
mkdir -p "$WD"
run() { # $1 name, list dir
  L=""; for i in 00 01 02 03 04 05 06 07 08 09 10 11; do L="$L $2/L$i.txt"; done
  "$SPEC" 2305843009213692799 $L > "$WD/$1.cnt" 2>/dev/null
  r=$(python3 -I "$PROOF" "$2" "$WD/$1.cnt" "$WD/$1.cnt" --q "$Q" --R "$R" | tail -1)
  echo "$1: $r"
}
mk() { rm -rf "$WD/$1"; cp -r "$LD" "$WD/$1"; }
# 1. superset of a word inside label 6 (2->2): triple (w,w,w') is compatible and non-constant
mk sup6; w=$(head -1 "$LD/L06.txt"); b=0; while [ $(( (w >> b) & 1 )) -eq 1 ]; do b=$((b+1)); done
echo $(( w | (1 << b) )) >> "$WD/sup6/L06.txt"; run sup6 "$WD/sup6"
# 2. superset of a word inside base label 3 (1->0)
mk sup3; w=$(head -1 "$LD/L03.txt"); b=0; while [ $(( (w >> b) & 1 )) -eq 1 ]; do b=$((b+1)); done
echo $(( w | (1 << b) )) >> "$WD/sup3/L03.txt"; run sup3 "$WD/sup3"
# 3. a word of label 4 (2->0) copied into label 8 (3->0): labels (4,4,8) from 223 land in 000
mk cross48; w=$(head -1 "$LD/L04.txt"); grep -qx "$w" "$LD/L08.txt" || echo "$w" >> "$WD/cross48/L08.txt"; run cross48 "$WD/cross48"
# 4. a word of label 5 (0->2) copied into label 0 (0->1) is NOT a control of the invariant
#    (it changes the walk set) -- skipped. Edge redirections use the true counts:
cp "$WD/sup6.cnt" /dev/null
L=""; for i in 00 01 02 03 04 05 06 07 08 09 10 11; do L="$L $LD/L$i.txt"; done
"$SPEC" 2305843009213692799 $L > "$WD/true.cnt" 2>/dev/null
for k in redirect11 redirect8; do
  echo "$k: $(python3 -I "$PROOF" "$LD" "$WD/true.cnt" "$WD/true.cnt" --q "$Q" --R "$R" --perturb $k | tail -1)"
done
echo "true: $(python3 -I "$PROOF" "$LD" "$WD/true.cnt" "$WD/true.cnt" --q "$Q" --R "$R" | tail -1)"
