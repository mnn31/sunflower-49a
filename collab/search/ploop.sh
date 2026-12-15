#!/bin/sh
# Plateau search. Usage: sh ploop.sh BIN_DIR START_LISTDIR WORK N SEED0
# Each step: direct candidates (no conflicts) + few-conflict candidates (<= 20), their conflicts,
# then round.py --plateau (improving and value-neutral exchanges, random order).
B=$1; cur=$2; W=$3; N=$4; s=$5; SD=$(dirname "$0")
mkdir -p "$W"
i=1
while [ $i -le $N ]; do
  L=""; for t in 00 01 02 03 04 05 06 07 08 09 10 11; do L="$L $cur/L$t.txt"; done
  "$B/cand" 2305843009213692799 0xFFF 0xFFF $L > "$W/d$i.txt" 2>/dev/null
  CAND_T=20 "$B/cand" 2305843009213692799 0xFFF 0x93F $L > "$W/f$i.txt" 2>/dev/null
  cat "$W/d$i.txt" "$W/f$i.txt" | "$B/conf" $L > "$W/c$i.txt"
  out=$(python3 -I "$SD/round.py" "$cur" "$W/c$i.txt" "$W/p$i" --plateau $((s+i)))
  echo "step $i: direct $(wc -l < "$W/d$i.txt"): $out"
  cur="$W/p$i"; i=$((i+1))
done
echo "final: $cur"
