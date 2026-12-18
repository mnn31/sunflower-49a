#!/bin/sh
# probe.sh AUT_BASE J MODE TAG : add state from J, compute big relation, scan words into new state
set -u
S=/tmp/claude-0/s/318807737737/scratchpad; B=$S/nsbin; H=/home/user/sunflower-49a/collab/push49
W=$S/ns/$4; mkdir -p $W
python3 -I $H/newstate49.py $1 $W/a.txt $2 $3 ${5:-1}
$B/cnt49 $W/a.txt > $W/a.cnt
python3 -I $H/rel49.py $W/a.txt $W/a.cnt --write-big $W/Rbig.txt --sens $W/sens.txt > $W/a.rel 2>&1
N=$(head -1 $W/a.txt); NN=$((N-1))
nb=$(wc -l < $W/Rbig.txt); nbN=$(grep -c "\b$NN\b" $W/Rbig.txt)
python3 -I $H/autedit.py $W/a.txt $W/b.txt --rel $W/Rbig.txt
: > $W/cands.txt
for i in $(seq 0 $NN); do $B/scan49 $W/b.txt $W/Rbig.txt $W/Rbig.txt $i $NN >> $W/cands.txt 2>>$W/scan.log; done
echo "$4 j=$2 $3 big=$nb withN=$nbN cands_into_N=$(grep -c . $W/cands.txt) $(grep -o 'rate.*' $W/a.rel | head -1)"
