LATCHED: 49a exchange search on Wright's 10-state 15-bit automaton (record 1.571635112267)
Search results so far (exact layer check with cnt49 + rel49 on each; certificates not yet built):
- Record automaton: saturated for single words (0 admissible words on all 100 edges, exact closure test).
- Round 1, p-bit parallel tempering: +202 / -63 words, rate 1.5716355808 (gain 4.7e-7).
- Round 1, p-bit population annealing (cool start): rate 1.5716356923 (gain 5.8e-7).
- Round 1, integer-programming baseline (HiGHS, 900 s, not proved optimal): +282 / -98 words, rate 1.5716372816 (gain 2.17e-6). On this instance the IP beats the p-bit sampler by about 4x.
- Round 2 (closure relation) after PT round 1: +2e-9 more.
Now: p-bit sampler with exchange moves and a narrower tempering ladder, rerun on the same instance; then more rounds and the exact certificate.
