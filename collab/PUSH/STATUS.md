LEAN READY (ship/49a-v3-lean, commit 4ff8604: all modules compile, axioms propext, Classical.choice, Quot.sound only)
LATCHED: 49a exchange search on Wright's 10-state 15-bit automaton
READY: ship/49a-v3 (shipped as teorth/optimizationproblems#1127; C_49 > 1.571642688886, gain 7.58e-6 over 1.571635112267 [NW2026-49a]; above open PR teorth/optimizationproblems#1093 at 1.571635184070193).
Checks: three counters agree on all 132,651 edge triples (one written separately); layer condition 0 violations with a relation equal to its forward closure; integer sub-eigenvector certificate and Sturm count; 7 negative controls rejected. Lean: READY in ship/49a-v3-lean (all modules compile, axioms propext, Classical.choice, Quot.sound only; BUILD_LOG.txt).
Search stopped: round 5 found no gain with any method. Engine: the integer program found the certified words; the p-bit sampler found smaller valid gains (METHODS.md). New states (11th, 12th): stopped 07:31Z, bar 1e-5 not reached; best 12 states C_49 > 1.571642801368, gain 1.12e-7, not shipped (collab/push49/newstate/README.md).

## New-state search log (11th state), bar 1e-5

06:42Z
- Copy route: new state 10 copies some or all of state j's exits, no entries yet, relation = largest valid one. 81 variants. Words admissible into state 10 from old states: 0 for most; at most 93, and only from weak states (3, 4, 5, 6, 7, 9). Reason: an old state and its copy share exit words, so a triple with both is never allowed, which blocks entries. The IP's best move on this route (k0_1) checked exactly gives rate 1.571642691412, gain 2.5e-9 (its first-order estimate 1.4e-6 was wrong).
- Fresh route: new state 10 with exits chosen from scratch, allowed to co-occur only with a set S of old states (S empty, single states, all 45 pairs). Exit words exist for many S, but entry words from old states: 0 in every case (2 from state 3 when S = {0,1}).
- Split route: move the words entering state j from one source state to a new state 10 that copies j's exits. 46 splits, all valid, same rate (a lift). Now screening each with an exchange round (closure and largest relation), checked exactly.

07:12Z (corrected 07:16Z)
- Split route screen: 71 of 92 rounds done (46 splits x closure/largest relation; IP 100 s each, result applied and checked exactly). Splits of state 7 admit 42 to 106 new words with no removal; most other splits admit 0 or 1. Best exact rate: 1.571642796261262 (split state 7, entries from state 0 moved to the new state, closure relation), gain 1.07e-7 in one round. Below the 1e-5 bar; iterating rounds on state-7 splits next.

07:31Z (stopped)
- Split route rounds: one more exchange round on the two best splits. 11 states: 1.571642798216; 12 states (state 7 split three ways): 1.571642801369, certified (cert49) as C_49 > 1.571642801368, gain 1.12e-7. The second round added only 2e-9 to 3e-9, so 1e-5 is out of reach on this route. p-bit sampler: 1.3e-9 first order on the 12-state round, 0 on the 11-state; the IP found the moves.
- Verdict: no new-state route reaches the 1e-5 bar. Nothing to ship. Details: collab/push49/newstate/README.md.
