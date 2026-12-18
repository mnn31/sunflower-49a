#!/bin/sh
# One exchange round. usage: sh round49.sh BIN AUT_IN REL(keep|cl|big) WORK SWEEPS [FEW] [IP_SECONDS]
# BIN holds cnt49 scan49 hyp49 pbit49. Relation: the one in AUT_IN (keep), its forward
# closure (cl) or its largest valid relation (big). Scans single words and few-block words,
# builds the conflict hypergraph, then runs in parallel: p-bit parallel tempering (2 seeds),
# p-bit population annealing, and the integer-programming baseline. Applies the state with the
# best first-order gain, checks the layer condition exactly (cnt49 + rel49) and writes an exact
# 12-digit certificate (cert49). Result: WORK/out.txt, WORK/out.cert.json, WORK/summary.txt.
set -eu
B=$1; IN=$2; REL=$3; W=$4; SW=$5; FEW=${6:-8}; IPT=${7:-900}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W"
"$B/cnt49" "$IN" > "$W/in.cnt"
python3 -I "$H/rel49.py" "$IN" "$W/in.cnt" --write-closure "$W/Rcl.txt" --write-big "$W/Rbig.txt" --sens "$W/sens.txt" > "$W/in.rel" || true
case "$REL" in
  keep) awk 'NR==2{t=$1} NR>2 && NR<=t+2' "$IN" > "$W/R.txt";;
  cl) cp "$W/Rcl.txt" "$W/R.txt";;
  big) cp "$W/Rbig.txt" "$W/R.txt";;
esac
python3 -I "$H/autedit.py" "$IN" "$W/a0.txt" --rel "$W/R.txt"
"$B/cnt49" "$W/a0.txt" > "$W/a0.cnt"
python3 -I "$H/rel49.py" "$W/a0.txt" "$W/a0.cnt" --sens "$W/sens.txt" > "$W/a0.rel" || { echo "relation $REL not valid"; cat "$W/a0.rel"; exit 1; }
FEW=$FEW "$B/scan49" "$W/a0.txt" "$W/R.txt" > "$W/cands.txt" 2> "$W/scan.log"
"$B/hyp49" "$W/a0.txt" "$W/R.txt" "$W/cands.txt" "$W/vars.txt" "$W/hyp.txt" 2> "$W/hyp.log"
for s in 1 2; do "$B/pbit49" "$W/vars.txt" "$W/hyp.txt" "$W/sens.txt" pt $s "$SW" "$W/pt$s.txt" > "$W/pt$s.out" 2> "$W/pt$s.log" & done
"$B/pbit49" "$W/vars.txt" "$W/hyp.txt" "$W/sens.txt" pa 7 $((SW / 3)) "$W/pa.txt" > "$W/pa.out" 2> "$W/pa.log" &
python3 -I "$H/ip49.py" "$W/vars.txt" "$W/hyp.txt" "$W/sens.txt" "$IPT" "$W/ip.txt" > "$W/ip.out" 2>&1 &
wait
g() { case "$1" in ip) sed -n 's/.*first-order gain \([^ ]*\) e-12.*/\1/p' "$W/ip.out";; *) sed -n 's/.*gain \([^ ]*\) e-12.*/\1/p' "$W/$1.out";; esac; }
for m in pt1 pt2 pa ip; do printf '%s %s\n' "$(g $m)" "$m"; done > "$W/gains.txt"
best=$(sort -g "$W/gains.txt" | tail -1 | cut -d' ' -f2)
python3 -I "$H/autedit.py" "$W/a0.txt" "$W/out.txt" $(cat "$W/$best.txt")
"$B/cnt49" "$W/out.txt" > "$W/out.cnt"
python3 -I "$H/rel49.py" "$W/out.txt" "$W/out.cnt" > "$W/out.rel" || { echo "APPLIED STATE INVALID"; cat "$W/out.rel"; exit 1; }
python3 -I "$H/cert49.py" "$W/out.txt" 12 "$W/out.cert.json" > "$W/out.cert.log"
{
  echo "relation $REL ($(wc -l < "$W/R.txt") triples); $(grep -c . "$W/cands.txt") candidates; $(tail -1 "$W/hyp.log")"
  echo "first-order gains (1e-12): $(tr '\n' ' ' < "$W/gains.txt")"
  echo "picked $best: $(grep -c '^+' "$W/$best.txt") added, $(grep -c '^-' "$W/$best.txt") removed"
  echo "$(grep rate "$W/a0.rel") -> $(grep rate "$W/out.rel")"
  cat "$W/out.cert.log"
} > "$W/summary.txt"
cat "$W/summary.txt"
