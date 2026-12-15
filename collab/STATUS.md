NEW-BOUND-READY
willk30's four-state certificate replays independently (REPLAY-PASS, C_49 > 1.570595149478801); re-optimising four of their twelve lists by exchange search (all else theirs) gives C_49 > 1.570595213541090, a gain of 6.406e-8 (`collab/bound-p3/`; the earlier step `collab/bound-r4/` gives 1.570595192910229).
Both bounds pass counters A (two primes) and B, willk30's own counter, the exact replay (Sturm root isolation, finite certificate at R = 46 resp. 45) and five negative controls each.
Lean: k-state walk theorem and four-state reduction proved (standard axioms only); the step check for the actual word lists is not yet in Lean. Search: these lists are a local optimum for single, exchange and plateau moves.

Details: `collab/REPLAY.md`, `collab/bound-p3/README.md`, `collab/LEAN.md`, `collab/search/README.md`.
