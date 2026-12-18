#!/bin/sh
# screen.sh DIR REL(cl|big): IP-only exchange round with exact check
S=/tmp/claude-0/s/318807737737/scratchpad; B=$S/nsbin; H=/home/user/sunflower-49a/collab/push49
D=$1; W=$D/scr_$2; mkdir -p $W; cd $W
if [ $2 = cl ]; then cp ../Rcl.txt R.txt; else cp ../Rbig.txt R.txt; fi
python3 -I $H/autedit.py ../a.txt a0.txt --rel R.txt; $B/cnt49 a0.txt > a0.cnt
python3 -I $H/rel49.py a0.txt a0.cnt --sens sens.txt > a0.rel 2>&1 || { echo "$D $2 base invalid"; exit; }
FEW=8 $B/scan49 a0.txt R.txt > cands.txt 2> scan.log
$B/hyp49 a0.txt R.txt cands.txt vars.txt hyp.txt 2> hyp.log
OMP_NUM_THREADS=1 python3 -I $H/ip49.py vars.txt hyp.txt sens.txt ${IPT:-100} ip.txt > ip.out 2>&1
python3 -I $H/autedit.py a0.txt out.txt $(cat ip.txt); $B/cnt49 out.txt > out.cnt
python3 -I $H/rel49.py out.txt out.cnt > out.rel 2>&1 && v=ok || v=INVALID
echo "$(basename $D) $2 cands=$(grep -c . cands.txt) $(grep -o 'first-order gain [^ ]*' ip.out) $v $(grep -o 'rate.*' out.rel)"
