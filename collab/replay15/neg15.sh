#!/bin/sh
# Negative controls for the 15-bit replay. usage: sh neg15.sh BIN_DIR LISTDIR WORK
# BIN_DIR holds count15 and count15b built from this folder. Each control must FAIL.
set -u
B=$1; L=$2; W=$3; H=$(cd "$(dirname "$0")" && pwd); Q=1.57162506806634606505
rm -rf "$W"; mkdir -p "$W"
run() { # name dir q [counts files]
  n=$1; d=$2; q=$3; shift 3
  "$B/count15" "$d" > "$W/$n.A" 2> "$W/$n.err" || { echo "$n: count15 refused: $(cat "$W/$n.err")"; return; }
  "$B/count15b" "$d" > "$W/$n.B"
  if cmp -s "$L/counts.txt" "$W/$n.A"; then c="counts equal counts.txt"; else c="counts DIFFER from counts.txt ($(diff "$L/counts.txt" "$W/$n.A" | grep -c '^>') of 4096 lines)"; fi
  v=$(python3 -I "$H/check15.py" "$d" "$q" "$W/$n.A" "$W/$n.B" "$@" | grep -E '^(FAIL|VERDICT)' | tr '\n' ' ')
  echo "$n: $c; $v"
}
cp -r "$L" "$W/flip"; w=$(head -1 "$L/0.txt"); sed -i "1s/.*/$((w ^ 1))/" "$W/flip/0.txt"
grep -qx "$((w ^ 1))" "$L/0.txt" && echo "flip: target already present, pick another"
run flip "$W/flip" $Q
cp -r "$L" "$W/flip15"; w=$(head -1 "$L/15.txt"); sed -i "1s/.*/$((w ^ 16384))/" "$W/flip15/15.txt"
run flip15 "$W/flip15" $Q
cp -r "$L" "$W/badword"; head -1 "$L/1.txt" >> "$W/badword/0.txt"
run badword "$W/badword" $Q
cp -r "$L" "$W/range"; echo 32768 >> "$W/range/3.txt"
run range "$W/range" $Q
awk 'NR==2{$4=$4+1} {print}' "$L/counts.txt" > "$W/tampered.txt"
run tampered "$L" $Q "$W/tampered.txt"
run qplus "$L" 1.57162506806634606506
run true "$L" $Q "$L/counts.txt"
