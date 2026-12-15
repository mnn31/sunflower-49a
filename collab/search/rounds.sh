#!/bin/sh
# Iterate exchange rounds. Usage: sh rounds.sh BIN_DIR START_LISTDIR WORK N
B=$1; cur=$2; W=$3; N=$4; SD=$(dirname "$0")
mkdir -p "$W"
i=1
while [ $i -le $N ]; do
  L=""; for t in 00 01 02 03 04 05 06 07 08 09 10 11; do L="$L $cur/L$t.txt"; done
  CAND_T=6 "$B/cand" 2305843009213692799 0xFFF 0x93F $L > "$W/few$i.txt" 2>/dev/null
  "$B/conf" $L < "$W/few$i.txt" > "$W/conf$i.txt"
  out=$(python3 -I "$SD/round.py" "$cur" "$W/conf$i.txt" "$W/r$i")
  echo "round $i: $out"
  case "$out" in *"removed 0 "*) break;; esac
  cur="$W/r$i"; i=$((i+1))
done
echo "final: $cur"
