#!/bin/sh
# Exchange rounds on the k-state model. Usage:
#   sh rounds26.sh BIN_DIR(spec, excl, conf26) START_LISTDIR(N.txt + edges26.txt) WORK N T "LISTS" [SEED0]
# Each round: counts (spec) for the invariant, few-conflict scan (<= T conflicts) of the given
# lists, their conflicts (conf26), round26.py (--plateau SEED if SEED0 is given).
B=$1; cur=$2; W=$3; N=$4; T=$5; LS=$6; SEED=${7:-}; SD=$(dirname "$0")
mkdir -p "$W"
i=1
while [ $i -le "$N" ]; do
  L=""; for t in $(seq 0 27); do L="$L $cur/$t.txt"; done
  "$B/spec" 2305843009213692799 $L > "$W/cnt$i.txt" 2>/dev/null
  rm -rf "$W/scan$i"
  python3 -I "$SD/scan26.py" "$B/excl" "$cur/edges26.txt" "$cur" "$W/cnt$i.txt" "$W/scan$i" $LS > "$W/scan$i.direct.log"
  SCAN_T=$T python3 -I "$SD/scan26.py" "$B/excl" "$cur/edges26.txt" "$cur" "$W/cnt$i.txt" "$W/scan$i" $LS > "$W/scan$i.few.log"
  for l in $LS; do awk -v l=$l '{print l, $1}' "$W/scan$i/cand_$l.txt"; cat "$W/scan$i/few_$l.txt"; done > "$W/cands$i.txt"
  "$B/conf26" "$W/scan$i/patterns.txt" $L < "$W/cands$i.txt" > "$W/conf$i.txt"
  if [ -n "$SEED" ]; then P="--plateau $((SEED+i))"; else P=""; fi
  out=$(python3 -I "$SD/round26.py" "$cur/edges26.txt" "$cur" "$W/cnt$i.txt" "$W/conf$i.txt" "$W/r$i" $P)
  cp "$cur/edges26.txt" "$W/r$i/"
  echo "round $i: direct $(cat $W/scan$i/cand_*.txt | wc -l), few $(cat $W/scan$i/few_*.txt | wc -l): $out"
  case "$out" in *"added 0 "*) [ -z "$SEED" ] && break;; esac
  cur="$W/r$i"; i=$((i+1))
done
echo "final: $cur"
