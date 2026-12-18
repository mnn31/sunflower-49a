#!/bin/sh
# fresh.sh "s1 s2 ..." TAG : new state 10 that co-occurs only with states in the set
S=/tmp/claude-0/s/318807737737/scratchpad; B=$S/nsbin; H=/home/user/sunflower-49a/collab/push49; A=/home/user/sunflower-49a/ship/49a-v3/certificate/automaton.txt
W=$S/ns/fr_$2; mkdir -p $W; cd $W
python3 - "$1" <<PY
import itertools,sys
Sset=set(map(int,sys.argv[1].split()))
tok=open("$A").read().split(); n=int(tok[0]); nt=int(tok[1])
R=[tuple(map(int,tok[2+3*k:5+3*k])) for k in range(nt)]
N=n
T=set(R)|{t for t in itertools.product(range(n+1),repeat=3) if N in t and all(x==N or x in Sset for x in t)}
open("RT.txt","w").write("".join("%d %d %d\n"%t for t in sorted(T)))
open("R0.txt","w").write("".join("%d %d %d\n"%t for t in sorted(R)))
PY
python3 -I $H/autedit.py $A a11.txt --n 11 --rel RT.txt
: > out.txt; : > in.txt
for a in $(seq 0 9); do $B/scan49 a11.txt RT.txt RT.txt 10 $a >> out.txt 2>>scan.log; done
for i in $(seq 0 9); do $B/scan49 a11.txt RT.txt RT.txt $i 10 >> in.txt 2>>scan.log; done
echo "$2 S={$1} out: $(awk '{print $2}' out.txt | sort -n | uniq -c | awk '{printf "%s:%s ",$2,$1}') | in: $(awk '{print $1}' in.txt | sort -n | uniq -c | awk '{printf "%s:%s ",$2,$1}')"
