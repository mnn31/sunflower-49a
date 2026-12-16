# Independent replay of willk30's 15-bit four-state certificate for C_49

**Verdict: PASS.** C_49 > 1.57162506806634606505 is confirmed by our own code. Two counters
written here agree with `counts.txt` on all 4,096 counts, and every exact check passes. Their Lean
proof builds here with only the standard axioms (item 5). The new bound beats Kawane's 1.570659483828804 by 9.656e-4
and willk30's 26-state bound 1.57059538467948451354 by 1.030e-3.

Certificate: github.com/willk30/optimization-certificates at commit
44f4759345d070c369faa4b25e743f8c84701044, folder `c49a-sunflower-15bit` (construction by willk30
(Will Kirschenman)). Request: willk30/optimization-certificates issue 1.

Model, from their README: four states. A walk starts in state 0 or 1 and writes its start bit.
Each step i -> j writes one word from `Replay/(4i+j).txt` as 15 bits, low bit first. The walk ends
in state 0 or 1 and writes the complement of its final state. Code written here is in
`collab/replay15/`.

| item | result |
|---|---|
| 1. SHA256SUMS | PASS |
| 2. own counter, 4,096 ordered list triples | PASS, no mismatches |
| 3. state rule, endpoints, injectivity | PASS |
| 4. rate and short certificates | PASS |
| 5. their verify.py and replay.sh | PASS |
| 5. their Lean build and #print axioms | PASS (standard axioms only); statements and data also reviewed |
| 6. negative controls | PASS (all 6 controls fail, true data passes) |

## 1. SHA256SUMS

All 47 entries match (`sha256sum -c`, 0 failures). SHA-256 of `SHA256SUMS` itself:
c833324a8d254a3f7e9a5f1e33e46cdf2993bf017984f6a7fb8e212667de372b. Log: `replay15/logs/sha256.log`.

## 2. Counts of compatible triples

For each ordered triple (A, B, C) of the 16 lists, count ordered word triples (a, b, c) in
A x B x C, repeats included, with no coordinate having exactly two ones.

- Counter 1 (`replay15/count15.c`) uses the pairwise rule: c must equal a & b on the bits of
  a | b and is free elsewhere. It also checks that every word is in [0, 2^15) and that no list
  repeats a word.
- Counter 2 (`replay15/count15b.c`) is written from the definition: the exactly-two-ones
  coordinates are ((a&b) | (a&c) | (b&c)) minus (a&b&c), masked to 15 bits.
- Both outputs are byte-identical to their `counts.txt` (SHA-256
  4d2dcde229503a19d8d5d2a25d92cae509042f85c985ff01c6445cb74854b973). Total 1,436,311 compatible
  triples. The counts are symmetric under permuting the three lists, and a pure Python recount of
  3 random list triples agrees.
- List sizes: 562, 324, 12, 10, 507, 361, 0, 0, 82, 35, 0, 0, 140, 64, 41, 2 (2,140 choices,
  2,073 distinct words). Shared words: files 1 and 8 (24), 1 and 12 (30), 2 and 3 (10),
  5 and 14 (2), 14 and 15 (1). The counts include them, so the state rule covers them.

## 3. State rule, endpoints and injectivity (`replay15/check15.py`)

Excluded sorted state triples: 002 003 011 013 112 113.

- All 387 positive steps from ordered source triples whose sorted form is allowed were checked.
  Each one reaches an allowed destination.
- Every positive step into a constant destination (t, t, t) has a constant source, and its count
  equals the list size. Lists have no repeated words, so only the diagonal word triples
  (w, w, w) occur: coinciding destinations force equal sources and equal words. 0 violations.
- Start: the compatible start-bit triples in {0,1}^3 give the sorted state triples 000, 001 and
  111, all allowed.
- End: the only allowed final triples in {0,1}^3 with compatible complemented bits are 000 and
  111. 011 is excluded by the rule, and 001 gives the bits 110, which have two ones. So the final
  states agree, and the backward induction gives equal walks and equal choices.
- Injectivity: two copies of one walk and one copy of another with the same output form a
  compatible triple, so the same argument applies.
- Brute force at one step (17 points; `replay15/fam.c`): 1,754 members, all distinct, and 0
  compatible triples of three distinct members. 1,754 = 562 + 324 + 507 + 361, the upper-left
  2 x 2 block of M.
- `States.lean`: the 64-bit mask 0xffccffdecd25ce53 of `allowed` decodes to exactly the six
  excluded sorted triples (`replay15/lean_data15.py`).

## 4. Rate (exact rationals)

- M rebuilt from the 16 file sizes: [[562,324,12,10],[507,361,0,0],[82,35,0,0],[140,64,41,2]],
  equal to the claimed M.
- Characteristic polynomial (Faddeev-LeVerrier): x^4 - 925x^3 + 38076x^2 + 214324x + 4576802.
  It equals the Bareiss determinants of xI - M at 6 points.
- Sturm, with q = 1.57162506806634606505: one real root above q^15 and none above
  (q + 10^-20)^15. The largest real root of a nonnegative matrix is its spectral radius, so
  1.57162506806634606505 < rho^(1/15) < 1.57162506806634606506.
- rho = 881.5241417711492903966306921410939564822403...
- rho^(1/15) = 1.57162506806634606505334406459271778...
- README short certificate: with v = (38,37,5,8), Mv - 881v = (6,26,6,861) > 0, and
  3143^15 < 881 x 2000^15. The one-step finish column is (886,868,117,204) >= v.
- Lean growth vector (parsed from `Lean/Vector.lean` and checked exactly): M vec >=
  (numer / 10^30) vec in every row, all entries positive and at most 10^38, and
  numer / 10^30 - q^15 = 2.8e-17 > 0.

## 5. Their tools and Lean

- `sh Replay/replay.sh` (their `verify.py`, then `direct.cpp` and `pairs.cpp`), run here on a
  copy: all PASS, all three counters reproduce `counts.txt`, all eight of their negative
  controls pass. Log: `replay15/logs/their_replay.log`.
- Lean build: PASS. Their `Lean/replay.sh` was run on a copy, with Lean 4.36.0 and the Mathlib
  build of our own `lean/` project (same pin, fc4f59e577feb1a4956671bc04ac18aaaf8cd842), in
  3 min 47 s. Every module compiles from source, and the script's own axiom check passes.
  `#print axioms` output:
  - `Walk49.capacity`: [propext, Classical.choice, Quot.sound]
  - `Walk49.Data.labels`: [propext, Classical.choice, Quot.sound]
  - `Walk49.Data.sizes`: [propext, Classical.choice, Quot.sound]
  - `Walk49.stack_bound`: [propext, Classical.choice, Quot.sound]
  - `Audit49.restated`: [propext, Classical.choice, Quot.sound]

  Log: `replay15/logs/their_lean.log`.
- Statement review:
  - `Walk49.stack_bound` states q < `sunflowerCapacity` and, for all large n,
    q^n < `maxSunflowerFree n`, with q = 157162506806634606505 / 10^20.
  - `Audit49.restated` restates both claims with fresh definitions: no three pairwise distinct
    sets with equal pairwise intersections, and the limsup of largest(n)^(1/n).
  - `C49a/Defs.lean` has the same four definitions as our `lean/C49a/Defs.lean`. Only a doc
    comment differs, and two unused record constants are removed.
  - `C49a/Gluing.lean` is identical to ours.
  - `C49a/Asymptotics.lean` is ours adapted from period 24 (dimension 26) to period 15
    (dimension 17), with unused 2 x 2 lemmas removed.
  - None of their Lean files contains `sorry`, `axiom`, `native_decide`, `implemented_by`,
    `extern` or `#eval` (text search).
- Data: our own parser expands the 653 trie nodes of `Data.lean` with the `words`/`push`
  semantics of `C49a/Sound.lean` (the root splits on the low bit). All 16 edges equal their raw
  lists, every nonempty trie has depth 15, and the empty edges are 1->2, 1->3, 2->2 and 2->3.
  The `M` in `States.lean` matches. Log: `replay15/logs/lean_data15.log`.

## 6. Negative controls (`replay15/neg15.sh`)

Each control fails and the true data passes.

| control | result |
|---|---|
| low bit of the first word of file 0 (0 -> 0) flipped | 160 count lines differ; state rule FAIL (bad destinations 011, non-diagonal constant steps) |
| top bit of the first word of file 15 (3 -> 3) flipped | 201 count lines differ; state rule FAIL (bad destination 013) |
| first word of file 1 (0 -> 1) added to file 0 (0 -> 0) | 73 count lines differ; state rule FAIL (destination 011); M, rate and certificate checks FAIL |
| word 32768 added to file 3 | counter refuses (out of range) |
| one entry of counts.txt raised by 1 | count files disagree, FAIL |
| claimed q raised to 1.57162506806634606506 | Sturm FAIL (no root above q^15) |

Logs: `replay15/logs/` (`check15.log`, `negative.log`, `fam1.log`, `lean_data15.log`,
`their_replay.log`, `their_lean.log`, `sha256.log`, counter 1 output, and a note that counter 2 is identical).

Proofs and Lean formalization assisted with Claude (Anthropic).
