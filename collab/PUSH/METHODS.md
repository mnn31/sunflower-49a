# Methods: p-bit sampler vs integer programming (49a exchange search)

Both methods solve the same instance: maximize the first-order rate gain
sum_{v on} h_v - sum_{v on now} h_v over the spins of `ISING.md`, with no bad triple fully on.
Gains are in units of 1e-12 of the rate (first order); every applied state is then checked
exactly (`cnt49`, `rel49.py`) and certified (`cert49.py`). Machine: 4 cores, one core per run.

## Round 1 (record automaton, Wright's relation, 12,812 spins, 315,240 bad sets)

| method | settings | time | first-order gain | exact rate after applying |
|---|---|---|---|---|
| p-bit parallel tempering | 24 replicas, 400 sweeps, single-spin p-bits | 31 s | 462,347 | 1.5716355808 |
| p-bit population annealing | 256 replicas, 200 steps, cool start | 5 min | 565,499 | 1.5716356923 |
| p-bit PT with exchange p-bits | 32 replicas, 600 sweeps | 12 min | 533,799 (best of 3 seeds) | not applied |
| p-bit PA with exchange p-bits | 256 replicas, 200 steps | 12 min | 532,477 | not applied |
| integer programming (HiGHS) | time limit 900 s, not proved optimal (dual bound 2,379,460) | 900 s | 2,144,070 | 1.5716372816 |

## Round 3 (from the round-1 IP state, new values and candidates, 12,487 spins)

| method | settings | time | first-order gain |
|---|---|---|---|
| p-bit PT with exchange p-bits | 32 replicas, 600 sweeps, 2 seeds | about 12 min | 109,441 |
| integer programming (HiGHS) | proved optimal | 461 s | 1,543,840 |

## Reading so far

On these instances the integer program finds 4 to 14 times more first-order gain than the p-bit
sampler. Its better solutions use coordinated swaps through valuable edges into states 0 and 1,
for example dropping two 2 -> 0 words (about 1e-6 each) to add words on 3 -> 0, 8 -> 0 and
9 -> 0. Single-spin and exchange p-bit moves rarely make such moves, because the values of the
words span seven orders of magnitude. The p-bit sampler does find valid gains over the record
on its own (round 1: +4.7e-7 to +5.8e-7 in the exact rate).


## All applied rounds (best state applied each round; exact rate after it)

| round | relation | p-bit PT (best of 2) | p-bit PA | IP | picked | exact rate after |
|---|---|---|---|---|---|---|
| A | Wright's 715 | 462,347 (24 replicas, single-spin) | not run | 2,144,070 (900 s, limit) | IP | 1.5716372816 |
| B | Wright's 715 | 109,441 | not run | 1,543,840 (461 s, optimal) | IP | 1.5716388229 |
| 1 | kept 715 | 28,913 | 0 | 88,182 (122 s, optimal) | IP | 1.5716389132 |
| 2 | closure, 706 | 2,139,600 | 1,988,470 | 3,703,090 | IP | 1.5716426160 |
| 3 | largest valid, 763 | 57,986 | 0 | 71,772 | IP | 1.5716426878 |
| 4 | kept 763 | 1,242 | 0 | 1,334 | IP | 1.5716426889 |
| 5 | closure, 709 | 0 | 0 | 0 | none | stop |

Rounds A and B were run by hand; rounds 1 to 5 by `loop49.sh` (600 PT sweeps with exchange
p-bits, 200 PA steps, IP limit 900 s, all four in parallel on 4 cores).

## Conclusion

The integer program is the engine that found the certified words: it won every round. The
p-bit sampler (exchange moves, parallel tempering, population annealing) finds valid gains on its
own (best alone: 1.5716356923 from the record in round A), and in round 2 it reached 58% of the
IP's first-order gain, but it did not beat the IP in any round. Shrinking the relation to its
forward closure (round 2) gave the largest single step, 3.7e-6.
