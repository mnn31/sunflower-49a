# Independent replay of the four-state certificate for 49a (willk30)

Verdict: **PASS.** The four-state construction of willk30 gives a family with property P
(antichain and no 3-sunflower) for every walk length, and

    C_49 > 1.570595149478801

The exact rate is rho^(1/24), rho the Perron root of the 4x4 matrix M below:

    rho          = 50762.38807538767408238799877071574290...
    rho^(1/24)   = 1.570595149478801579067594194092189...
    floor at 15  = 1.570595149478801 (the claimed decimal)

Gain over our record 1.570593862443117: 1.287035684e-6.

Proofs and Lean formalization assisted with Claude (Anthropic).

## What was replayed

Input: `49a-four-state-replay.zip`, attached by willk30 to teorth/optimizationproblems PR 807
(SHA-256 `ed80422d7eda339f01dbd693028634bfb4564b76ee931fa7bd1436db8413f336`, 21 files, the
SHA256SUMS inside all match). A copy is in `collab/willk30-four-state/`.

Everything below was computed by code in `collab/replay/`, written from the README of the
certificate only (the model and the file formats), without using the certificate's own programs.
willk30's `verify.py` was also run afterwards and prints PASS here; its 30 digit floor
`1.570595149478801579067594194092` equals ours.

### 1. The lists and their relation to our block (`prep.py`)

| label | from | to | words |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 16048 |
| 1 | 1 | 1 | 26497 |
| 2 | 0 | 0 | 26497 |
| 3 | 1 | 0 | 36688 |
| 4 | 2 | 0 | 2635 |
| 5 | 0 | 2 | 18 |
| 6 | 2 | 2 | 10457 |
| 7 | 2 | 3 | 9088 |
| 8 | 3 | 0 | 10 |
| 9 | 3 | 2 | 29869 |
| 10 | 3 | 3 | 26497 |
| 11 | 2 | 1 | 20 |

- No list has a repeated word; every word is below 2^24.
- `base.txt` (labels 0 to 3) is our 105,730-set block with 95 extra sets exchanged:
  `added.txt` is exactly base minus ours, `removed.txt` exactly ours minus base, and the
  reconstruction has SHA-256 `6768593b...8c64`, identical to `certificate/block_masks.txt`.
- The base block alone passes our `verifier/chk1.c` (105,730 constant triples, 0 non-constant),
  ports 16048, 26497, 26497, 36688. As a two-state chain it already gives
  1.5705940859767063..., above our 1.5705938624431176....

### 2. The 1,728 ordered label-triple counts, by two new counters

For labels (a, b, c) the count is the number of ordered word triples (x, y, z) from the three
lists with x&y = x&z = y&z (no coordinate with exactly two ones).

- Counter A (`spec.c`, new algorithm): the 2x2x2 indicator [a+b+c != 2] has tensor rank 2,
  T(a,b,c) = l1 r1^(a+b+c) + l2 r2^(a+b+c) with r1, r2 the roots of u^2+u-1. So every count is
  a sum over 2^24 points of a product of three per-coordinate transforms. Computed modulo two
  different primes near 2^61 (counts are below 2^46); both runs agree. About 30 s each.
- Counter B (`trie.c`): simultaneous descent of three sorted lists over the 24 bits, following
  only the five allowed bit patterns, exact 64-bit integers, no caching (22 minutes, one core).
- Both counters were first validated against a pure brute force on three random sets of twelve
  lists (all 1,728 counts each time, `validate.py`).

Result: A (both primes) = B = willk30's `counts.txt` on all 1,728 ordered triples. 870 triples are
positive.

### 3. Property P for every length (`proof.py`, exact integers)

Two independent arguments, both pass:

- Invariant on ordered state triples. Starting from the start-bit compatible triples
  (000, 001, 010, 100, 111) and closing under all steps with a positive count, 34 ordered triples
  are reachable; as sorted triples: 000 001 003 012 022 023 111 122 133 222 223 333 (the same
  list as in the certificate's README). No reachable non-constant triple passes the end bit, and
  every positive step into a constant triple has three equal labels and count equal to the list
  size (only the diagonal). Backward induction then gives P and injectivity of the encoding.
- Transfer identity. On the 64-dimensional space of ordered state triples, the number of
  compatible ordered triples of walks equals the number of walks for k = 0, ..., 140. The
  difference is x^T D^k y for a 68 x 68 matrix D, so equality for k = 0..67 gives it for all k
  (Cayley-Hamilton). Equality means only diagonal triples of walks are compatible.

Explicit check: a 50-point family of 447,790 sets (all 47,790 length-2 walks through state 2,
plus 400,000 random ordinary length-2 walks) passes `chk1.c`; adding one superset makes it fail.
Length 2 has 5,376,459,440 walks and length 3 has 272,941,587,149,020, as in the README.

### 4. The rate

    M = [[26497, 16048,    18,     0],
         [36688, 26497,     0,     0],
         [ 2635,    20, 10457,  9088],
         [   10,     0, 29869, 26497]]

walks of length k = u^T M^k u, u = (1, 1, 0, 0). Characteristic polynomial (exact):

    x^4 - 89948 x^3 + 2077244488 x^2 - 4483540014848 x + 605057038301715

M is irreducible. A Sturm sequence in exact rationals shows exactly one real root in
(q^24, (q + 10^-15)^24) and none above, with q = 1.570595149478801; so the 15 digit floor of
rho^(1/24) is q. The finite certificate (S = 10^80, A_0 = floor(S M / q^24), squaring with floor)
first gives 100 u^T A_R u > 101 S q^2 at R = 45, as claimed (chain of 2^45 blocks).

A Collatz-Wielandt certificate is also given (`cw_cert.py`): integer v > 0 with
M v >= lambda v entrywise for lambda = 50762.38807538765 > q^24. This is the form used in Lean.

### 5. Negative controls (`negative.sh`)

Each must give RESULT: FAIL, and does:

| control | what fails |
|---|---|
| superset of a word added inside label 6 | invariant, diagonal, transfer identity |
| superset of a word added inside base label 3 | invariant, diagonal, transfer identity |
| a word of label 4 copied into label 8 | invariant, diagonal, transfer identity |
| label 11 redirected to 2 -> 0 | invariant, transfer identity, bound |
| label 8 redirected to 3 -> 1 | invariant, transfer identity |

The unmodified data gives RESULT: PASS.

Logs of these runs are in `collab/replay/logs/`.

## How to rerun

    python3 -I collab/replay/prep.py collab/willk30-four-state certificate/block_masks.txt LISTS
    cc -O3 -march=native -fopenmp -o spec collab/replay/spec.c
    cc -O3 -march=native -o trie collab/replay/trie.c
    ./spec 2305843009213692799 LISTS/L00.txt ... LISTS/L11.txt > A1.txt
    ./spec 2305843009213692671 LISTS/L00.txt ... LISTS/L11.txt > A2.txt
    ./trie 24 LISTS/L00.txt ... LISTS/L11.txt > B.txt
    python3 -I collab/replay/proof.py LISTS A1.txt B.txt collab/willk30-four-state/counts.txt
    python3 -I collab/replay/validate.py ./spec ./trie WORKDIR
    sh collab/replay/negative.sh ./spec LISTS WORKDIR collab/replay/proof.py

## Not done

- No human referee yet. The bound should keep its asterisk until someone else replays it.
- The Lean side proves the reduction (any word lists of these sizes satisfying the local step
  condition give the bound) but not yet the local step condition for the actual lists; see
  `collab/LEAN.md`.
