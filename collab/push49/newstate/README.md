# New-state search for 49a (11th and 12th state), 18 Dec 2026

Goal: beat C_49 > 1.571642688886 (teorth/optimizationproblems#1127) by at least 1e-5 using extra
states. Base: the v3 automaton (Wright's 10-state 15-bit automaton after our exchange rounds).
Result: no route reached the bar. Best: 12 states, C_49 > 1.571642801368 (certified),
gain 1.12e-7. Not shipped.

## Routes

1. Copy (newstate49.py, probe49.sh, copy_sweep.txt). New state copies some or all of state j's
   exits, no entries, largest valid relation. 81 variants. Entry words from old states: 0 in most,
   at most 93 and only from weak states. Reason: an old state and its copy share exit words, so
   triples holding both are never allowed, which blocks entries. The IP's best move checked
   exactly: gain 2.5e-9 (its first-order estimate, 1.4e-6, was wrong because the new state had
   no entries).
2. Fresh (fresh49.sh, fresh_sweep.txt). New state with exits chosen from scratch, allowed to
   co-occur only with a set S of old states (S empty, singles, all 45 pairs). Exit words exist
   for many S; entry words from old states: 0 in every case but one (2 words).
3. Split (split49.py, msplit49.py, screen49.sh, split_screen.txt, msplit_screen.txt). Move
   the words entering state j from some source states to a new copy of j (a lift: valid, same
   rate), then run exchange rounds under the new closure or largest relation. 46 single splits x
   2 relations, IP 100 s each, applied and checked exactly. Only splits of state 7 (one exit
   word) open room: 42 to 106 words admissible with no removal.

| Automaton | States | Exact rate | Gain over 1.571642688886 |
|---|---|---|---|
| split 7, entries from 0 | 11 | 1.571642796261 | 1.07e-7 |
| same, one more round | 11 | 1.571642798216 | 1.09e-7 |
| split 7 three ways ({0},{3},rest) | 12 | 1.571642798193 | 1.09e-7 |
| same, one more round (best12.txt) | 12 | 1.571642801369 | 1.12e-7 |
| split 7 two ways ({0,3},{8,9}) | 12 | 1.571642749097 | 6.0e-8 |

The second round added only 2e-9 to 3e-9, so more rounds will not reach 1e-5 (100 times more).
Engines: the p-bit sampler (parallel tempering) found 1.3e-9 first order on the 12-state round,
0 on the 11-state round; the IP found the moves above. A 15-state split of state 7 gave a
hypergraph of 2 million hyperedges and its IP ran out of memory.

## best12.txt

12 states, 1,038 relation triples, 57 edges, 3,613 words. Checks run: cnt49 counts, rel49
(0 layer violations, closure inside the relation, contains the start triples), cert49
(bound 1571642801368/10^12, integer sub-eigenvector and start-up cover, Sturm count 1 above
q^15 and 0 above (q + 10^-12)^15). Not run: the second and third counters, negative controls,
Lean. The scripts here keep the scratch paths they ran with.
