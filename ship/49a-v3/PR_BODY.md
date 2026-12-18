49a: improved lower bound C_49a > 1.571642688886* [GuptaC492026b]

This raises the 49a lower bound from 1.571635112267* [NW2026-49a] to **1.571642688886** (gain 7.58e-6). It is also above the open PR teorth/optimizationproblems#1093 (1.571635184070193).

**Construction.** It uses the same 10-state, 15-bit walk framework as [KirC492026b], [DuC492026b] and [NW2026-49a]. An exchange search swapped words on the edge lists and kept the layer condition for a forward-closed relation of 709 state triples.
- The automaton has 51 edges and 3,536 words.
- It keeps 2,493 of Du's words and 513 of Wright's added words.
- 530 words are new.
- The certified value is the 12-digit floor of rho(M)^(1/15) = 1.5716426888865005...

**Verification** (pinned: https://github.com/mnn31/sunflower-49a/tree/b8d112cd91dca193f524eca465e4bf73381f8154/ship/49a-v3). All code was written for this result. Replay with `sh verifiers/verify49.sh certificate/automaton.txt certificate/certificate.json` (about 20 s).
- Three counters agree on all 132,651 ordered edge triples. One of them was written separately, without access to the other two.
- The layer condition has 0 violations. The relation equals its own forward closure and has the start triples and no 011 triple.
- The integer certificate checks: sub-eigenvector, start-up cover and rate inequality all hold. A Sturm count of the exact characteristic polynomial confirms the 12-digit floor.
- 7 negative controls are all rejected.
- Lean: the data file for the Lean project of [NW2026-49a] is included. The kernel-checked build is a follow-up, so the value is starred.

**Credits.** G. Du [DuC492026b] (framework, Lean walk and gluing proof, base automaton). Devin Wright [NW2026-49a] (extended automaton, forward-closed relation, certificate format). Will Kirschenman [KirC492026b] (15-bit walk; walk lemma [KirC492026], [KGC492026]). Our earlier rows: [GuptaC492026], and [KGC492026] with Will Kirschenman.

Proofs and Lean formalization assisted with Claude (Anthropic).
