#!/bin/sh
# Repeat round49.sh until a round's picked first-order gain is below 1 (1e-12 units) or N rounds.
# usage: sh loop49.sh BIN START_AUT WORK N SWEEPS "REL1 REL2 ..." (relations cycled per round)
set -u
B=$1; cur=$2; W=$3; N=$4; SW=$5; RELS=$6; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W"; i=1
while [ $i -le $N ]; do
  set -- $RELS; k=$(( (i - 1) % $# + 1 )); eval rel=\${$k}
  sh "$H/round49.sh" "$B" "$cur" "$rel" "$W/r$i" "$SW" > "$W/r$i.log" 2>&1 || { echo "round $i failed"; cat "$W/r$i.log"; exit 1; }
  echo "== round $i"; cat "$W/r$i/summary.txt"
  top=$(sort -g "$W/r$i/gains.txt" | tail -1 | cut -d' ' -f1)
  cur="$W/r$i/out.txt"
  awk -v t="$top" 'BEGIN{exit !(t+0 < 1)}' && { echo "stop: no first-order gain"; break; }
  i=$((i + 1))
done
echo "final: $cur"
