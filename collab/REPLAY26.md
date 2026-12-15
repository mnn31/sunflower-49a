# Independent replay of willk30's 26-state certificate for C_49

**Verdict: PASS.** C_49 > 1.57059538467948451354 is confirmed by our own code: two counters
(three runs) and willk30's counter agree on all 21,952 counts, and every exact check passes.
The Lean proof was not built here (section 6).

Certificate: github.com/willk30/optimization-certificates at commit
fd69526a46df8397ea8bf793ec46d7e681502b6f, folder `c49a-sunflower-26` (construction by willk30
(Will Kirschenman); edge 2 -> 0 uses their 3,005-word integer-program list). All 94 files match
their `SHA256SUMS` (SHA-256 of that file: a6090f89f00610183c8afb12659f17841230e1792ab57e9eb60ff5fd4219b738).

Everything below was computed with code written here (`collab/replay/`, `collab/replay26/`),
from the model in their README and PROOF.md: 26 states, 100 edges (`Replay49/edges26.txt`, at
most one edge per ordered state pair), 28 word lists (`Replay49/0.txt` .. `27.txt`); a walk starts
in state 0 or 1, writes its start bit, one 24-bit word per step and the complement of its final
state, which must be 0 or 1.

## 1. Counts of compatible triples (21,952 ordered list triples)

- Counter A (`replay/spec.c`, now for any number of lists): rank-2 tensor transform modulo a
  61-bit prime. Two primes (2305843009213692799, 2305843009213692671) give identical files.
  The generalised program reproduces our earlier 1,728 four-state counts byte for byte.
- Counter B (`replay/trie.c`, now with slicing for parallel runs): exact simultaneous descent of
  three sorted lists, every ordered triple computed separately, no caching. Identical to counter A
  on all 21,952 triples (4 parallel slices, 40 minutes).
- willk30's `direct.cpp` (compiled and run here): identical to counter A on all 21,952 triples.

## 2. Property P for every length (`replay/proof26.py`)

- Closure over **ordered** state triples (no sorting) from the compatible start triples:
  7,085 ordered triples, 1,365 sorted, as their README states.
- No reachable non-constant triple survives the end bits.
- Every positive step from a reachable triple into a constant triple uses one edge three times,
  with count equal to the list size (only diagonal word triples): 0 violations.
- Transfer identity: #compatible ordered walk triples = #walks for k = 0..100.

## 3. Rate

M (26 x 26, M_ij = size of the list on edge i -> j); characteristic polynomial by
Faddeev-LeVerrier, equal to Bareiss determinants of xI - M at x = 0, 1, 2, 3, 50000. Sturm
sequences in exact rationals, q = 1.57059538467948451354:

- exactly one real root above q^24 and none above (q + 10^-20)^24, so q is the 20-digit floor;
- rho = 50762.57051887337728055884225971858136...
- rate rho^(1/24) = 1.57059538467948451354120291254191...
- M is strongly connected;
- finite integer witness (A0 = floor(10^80 M / q^24), repeated squaring with floor): holds at
  R = 64 squarings, as their PROOF.md states.

Gain: 1.522e-6 over our record 1.570593862443117; 2.352e-7 over willk30's four-state
1.570595149478801; 1.711e-7 over our exchange result 1.570595213541090 (`collab/bound-p3/`).

## 4. Negative controls (`replay26/neg26.sh`)

All FAIL, each through the invariant checks; the true data PASSES:

| control | first failing check |
|---|---|
| one-bit superset added to list 7 (2 -> 2 and other loops) | end bits; 1,170 non-diagonal steps into constant triples |
| one-bit superset added to list 3 (1 -> 0) | end bits; 682 non-diagonal steps |
| first word of list 5 (2 -> 0) copied into list 9 (3 -> 0) | end bits; 684 non-diagonal steps |
| count(4,4,4) raised by 6 | 13 non-diagonal steps; transfer identity |
| loop 3 -> 3 redirected to 3 -> 1 | end bits; 54 non-diagonal steps |

## 5. The one-edge limit (`replay26/edge_check.py`, `replay26/excl.c`)

Written from the README model only (not from their `edge_bound.py`); only their `matching.txt`
pairs are read as data. The eleven fixed four-state lists are exactly willk30's original lists.

- Fixed-edge forward and backward reachable sets: 34 ordered triples each (12 sorted).
- Words of 2^24 not excluded by a one-word violation (19 list pairs for (x,y,z), 6 lists for
  (x,x,f)), computed by a transposed rank-2 transform and a superset-sum transform, both primes
  agree, checked against brute force on 6,142 test words: **4,148**, as claimed.
- The 3,005-word list lies inside these 4,148 words.
- `matching.txt`: 1,143 pairwise disjoint pairs of remaining words; each pair has a violation
  using both words (checked directly against the fixed lists). So any admissible list has at most
  4,148 - 1,143 = **3,005** words, and their list attains it. As their README says, this is the
  maximum for that edge with the other eleven four-state edges fixed, nothing more.

Logs: `replay26/logs/` (counts of counter A; notes that the other three count files are
identical; `proof26.log`, `negative.log`, `edge_check.log`, `lean_data_check.log`).

## 6. Lean (`Walk49`)

- Not built in this replay (running their build script was not permitted in this environment).
- Statement review: `Walk49.stack_bound` states q < `sunflowerCapacity` and, for all large n,
  q^n < `maxSunflowerFree n`, with q = 157059538467948451354 / 10^20. `sunflowerCapacity` and
  `maxSunflowerFree` come from `Walk49/C49a/Defs.lean`, byte for byte our `lean/C49a/Defs.lean`
  (limsup of f(n)^(1/n), f(n) = largest 3-sunflower-free family on n points); the other three
  files in `Walk49/C49a` are also identical to ours. `Audit49.restated` restates the same claim
  with fresh definitions (no three pairwise distinct sets with all pairwise intersections equal).
  This matches the README.
- Data: our own parser of `Walk49/Data.lean` expands its 1,550 Cartesian products (4-bit core
  times two 10-bit word lists, layout core | A << 4 | B << 14) into 1,347,397 edge-word pairs and
  finds every one of the 100 edges equal to its raw list, with no duplicates and no extra edges
  (`replay26/lean_data_check.py`).
- `#print axioms`: not run here.

Proofs and Lean formalization assisted with Claude (Anthropic).
