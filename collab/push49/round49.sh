#!/bin/sh
# One exchange round. usage: sh round49.sh BIN AUT_IN REL(cl|big) WORK SWEEPS [FEW]
# BIN holds cnt49 scan49 hyp49 pbit49. Picks the relation (forward closure or largest valid
# relation of AUT_IN), scans single words and few-block words, builds the conflict
# hypergraph, runs p-bit PT (3 seeds) and population annealing in parallel, applies the best
# state and checks the layer condition exactly. Result: WORK/out.txt (automaton with the relation used).
set -eu
B=$1; IN=$2; REL=$3; W=$4; SW=$5; FEW=${6:-8}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W"
"$B/cnt49" "$IN" > "$W/in.cnt"
python3 -I "$H/rel49.py" "$IN" "$W/in.cnt" --write-closure "$W/Rcl.txt" --write-big "$W/Rbig.txt" --sens "$W/sens.txt" > "$W/in.rel" || true
R="$W/R$REL.txt"; [ "$REL" = cl ] || R="$W/Rbig.txt"
python3 -I "$H/autedit.py" "$IN" "$W/a0.txt" --rel "$R"
"$B/cnt49" "$W/a0.txt" > "$W/a0.cnt"
python3 -I "$H/rel49.py" "$W/a0.txt" "$W/a0.cnt" > "$W/a0.rel" || { echo "relation $REL not valid"; cat "$W/a0.rel"; exit 1; }
FEW=$FEW "$B/scan49" "$W/a0.txt" "$R" > "$W/cands.txt" 2> "$W/scan.log"
"$B/hyp49" "$W/a0.txt" "$R" "$W/cands.txt" "$W/vars.txt" "$W/hyp.txt" 2> "$W/hyp.log"
for s in 1 2 3; do "$B/pbit49" "$W/vars.txt" "$W/hyp.txt" "$W/sens.txt" pt $s "$SW" "$W/pt$s.txt" > "$W/pt$s.out" 2> "$W/pt$s.log" & done
"$B/pbit49" "$W/vars.txt" "$W/hyp.txt" "$W/sens.txt" pa 7 "$SW" "$W/pa.txt" > "$W/pa.out" 2> "$W/pa.log" &
wait
best=$(for m in pt1 pt2 pt3 pa; do printf '%s %s\n' "$(sed 's/.*gain \([^ ]*\) e-12.*/\1/' "$W/$m.out")" "$m"; done | sort -g | tail -1 | cut -d' ' -f2)
cat "$W"/pt?.out "$W/pa.out"
python3 -I "$H/autedit.py" "$W/a0.txt" "$W/out.txt" $(cat "$W/$best.txt")
"$B/cnt49" "$W/out.txt" > "$W/out.cnt"
python3 -I "$H/rel49.py" "$W/out.txt" "$W/out.cnt" > "$W/out.rel" || { echo "APPLIED STATE INVALID"; cat "$W/out.rel"; exit 1; }
echo "round: relation $REL, $(grep -c . "$W/cands.txt") candidates, $(cat "$W/hyp.log" | tail -1)"
echo "picked $best; $(grep rate "$W/in.rel") -> $(grep rate "$W/out.rel")"
