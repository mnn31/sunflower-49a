#!/bin/sh
# Negative controls for the 26-state replay: each must make proof26.py print RESULT: FAIL.
# Usage: sh neg26.sh SPEC LISTDIR(with N.txt and edges26.txt) WORKDIR PROOF26_PY Q
set -u
SPEC=$1; LD=$2; WD=$3; PROOF=$4; Q=$5
mkdir -p "$WD"
lists() { for i in $(seq 0 27); do printf "%s/%d.txt " "$1" "$i"; done; }
run() { # $1 name, $2 list dir
  "$SPEC" 2305843009213692799 $(lists "$2") > "$WD/$1.cnt" 2>/dev/null
  echo "$1: $(python3 -I "$PROOF" "$LD/edges26.txt" "$2" "$Q" "$WD/$1.cnt" "$WD/$1.cnt" --kmax 12 | tail -1)"
}
mk() { rm -rf "$WD/$1"; mkdir -p "$WD/$1"; cp "$LD"/[0-9]*.txt "$WD/$1/"; }
sup() { # $1 name, $2 list: add a one-bit superset of the list's first word
  mk "$1"; w=$(head -1 "$LD/$2.txt"); b=0; while [ $(( (w >> b) & 1 )) -eq 1 ]; do b=$((b+1)); done
  (cat "$LD/$2.txt"; echo $(( w | (1 << b) ))) | sort -n > "$WD/$1/$2.txt"; run "$1" "$WD/$1"; }
# 1. superset inside list 7 (the 2->2 loop, reused on many loops)
sup sup7 7
# 2. superset inside list 3 (1->0)
sup sup3 3
# 3. first word of list 5 (2->0) copied into list 9 (3->0): edges 2->0, 2->0, 3->0 from 223 meet in 000
mk cross59; w=$(head -1 "$LD/5.txt"); (cat "$LD/9.txt"; grep -qx "$w" "$LD/9.txt" || echo "$w") | sort -n > "$WD/cross59/9.txt"; run cross59 "$WD/cross59"
# 4, 5. true counts with a raised diagonal count, and with the 3->3 loop redirected to 3->1
"$SPEC" 2305843009213692799 $(lists "$LD") > "$WD/true.cnt" 2>/dev/null
for k in diag redirect33; do
  echo "$k: $(python3 -I "$PROOF" "$LD/edges26.txt" "$LD" "$Q" "$WD/true.cnt" "$WD/true.cnt" --kmax 12 --perturb $k | tail -1)"
done
echo "true: $(python3 -I "$PROOF" "$LD/edges26.txt" "$LD" "$Q" "$WD/true.cnt" "$WD/true.cnt" --kmax 12 | tail -1)"
