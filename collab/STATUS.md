REPLAY15-PASS
willk30's 15-bit four-state certificate replays independently: two counters written here match counts.txt on all 4,096 counts, the state rule, endpoints and injectivity check out, and exact Sturm isolation gives 1.57162506806634606505 < rho^(1/15) < 1.57162506806634606506 (beats Kawane's 1.570659483828804 by 9.656e-4); six negative controls fail as they should.
Their verify.py and replay.sh pass here; their Lean proof builds here (Lean 4.36.0, pinned Mathlib) and #print axioms shows only propext, Classical.choice, Quot.sound for stack_bound and Audit49.restated; Data.lean equals the raw lists by our own parser.
Earlier: REPLAY26-PASS for the 26-state certificate; our r4/p3 bounds are superseded; the 26-state search (single words, exchanges, plateau) found no gain.

Details: `collab/REPLAY15.md`, `collab/REPLAY26.md`, `collab/REPLAY.md`, `collab/search/README.md`.
