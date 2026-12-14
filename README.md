# C_49 (Erdős-Szemerédi 3-sunflower-free capacity): lower bound > 1.570593862443117

Author: Manan Gupta. Date of the result: 14 Dec 2026.

Proofs and Lean formalization assisted with Claude (Anthropic).

## Statement

Let f(n) be the largest size of a family of subsets of an n-point set with no
3-sunflower, and C_49 = lim f(n)^(1/n). Then

    C_49 >= (26499 + sqrt(588663556))^(1/24) = 1.570593862443117674478077484623...
    C_49 >  1.570593862443117

Record on the page of the constant at the time of writing:
`> 1.570435863839853` ([FultzC492026], 13 Dec 2026). Increase: 1.58e-4.


## Lean proof

`lean/` proves in Lean 4 with Mathlib (toolchain v4.36.0, module system) that
`(26499 + sqrt(16046 * 36686))^(1/24) <= C_49`, `1.570593862443117 < C_49`, and
`f(n) > 1.570593862443117^n` for all large `n` (theorem `C49aSunflower.c49a_sunflower_lower_bound`;
statement in `lean/Challenge.lean`, proof in `lean/Solution.lean`). `lake build` succeeds and
`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` (no `native_decide`).

## What kind of improvement this is

A 4th decimal gain, about 22 times the previous record step. It is not a new
block design. It keeps the gluing skeleton of G. Du's 26-point block and
re-optimises the extra sets added on top of it.

## The block

26 points. Bits 0 to 5 are the core (bit 0 = left port, bit 1 = right port),
bits 6 to 15 the first pendant, bits 16 to 25 the second pendant.

1. H is the 121-set family on Z_11 of [Cla2026]: the images of
   {0,1,2,3,4,5,6}, {0,1,2,3,4,6,7}, {0,1,2,6,9} under x -> ax+b with a a nonzero
   square mod 11. With root 0, its link has 75 sets and its deletion 46 sets
   (as 10-point sets).
2. X is the 27-set family on eight points of [DuC492026]. Attaching a copy of H
   at each of its two attachment points (opposite-port gluing, twice) gives
   104,866 sets. This part is identical in [DuC492026] and [FultzC492026].
3. 864 further sets, listed in `certificate/extras_masks.txt`. They replace the
   610 added sets of [DuC492026] and the ten of [FultzC492026] (none of the 864
   is one of those). By pendant traces (first, second):

   | first pendant | second pendant | number |
   | --- | --- | --- |
   | not a trace of H | empty | 342 |
   | empty | not a trace of H | 342 |
   | deletion trace of H | empty | 60 |
   | empty | deletion trace of H | 60 |
   | not a trace of H | not a trace of H | 60 (these have empty core) |

Total 105,730 sets. Port counts in the order 00, 01, 10, 11 (does the set
contain point 0, point 1): 16046, 26499, 26499, 36686.

## From the block to the bound

Property P of a family: A∩B = A∩C = B∩C implies A = B = C, for all members
A, B, C (repetitions allowed). P is the same as "antichain and no 3-sunflower".

Gluing two blocks at opposite ports: take all (A minus right port) ∪ (B minus
left port) where exactly one of "A contains its right port", "B contains its
left port" holds. Both junction points are deleted. If both blocks have P, the
pairs map injectively and the glued family has P. This is the gluing lemma of
[DEGKM1997] (Lemma 4.4) in the strong form used and proved in Lean by
[DuC492026] and [FultzC492026]; an independent written proof is in
`independent/B/LEMMA.md`.

So a chain of k copies of the block is a family with P on 24k+2 points with
exactly 1^T M^k 1 members, M = [[26499, 16046], [36686, 26499]]. The Perron
root is 26499 + sqrt(16046*36686), which is irrational (588663556 is not a
square), and the rate is its 24th root.

Finite form (the certified value): q = 1.570593862443117 exactly as a rational,
S = 10^80, A_0 = floor(S*M/q^24) entrywise, then 44 times A -> floor(A*A/S)
(matrix product, then entrywise floor). All entries are non-negative and every
floor rounds down, so A_j <= S*(M/q^24)^(2^j) entrywise. The final matrix has
100*sum(A_44) > 101*S*q^2, so the chain of 2^44 blocks has more than q^n sets on
n = 24*2^44+2 = 422,212,465,065,986 points. Families with P are closed under
disjoint products, so C_49 > q.

## Files

- `certificate/block_masks.txt`: the 105,730 sets as decimal 26-bit integers.
  SHA-256 `6768593ba964988b6c44ff87ea41191a12249ab9855b91332ba8c25a45cd8c64`.
- `certificate/extras_masks.txt`: the 864 extra sets (mask, core, first pendant, second pendant).
- `certificate/certificate.json`: port counts, exact rate, 15 and 30 digit floors, finite certificate.
- `verifier/build_block.py`: rebuilds the block from the description above and compares with the file.
- `verifier/chk1.c`: exhaustive check of P and the port counts (about 10 s).
- `verifier/chk2.rs`: the same check with a different algorithm (about 9 min).
- `verifier/certify.py`: integer-only check of the rate and of the finite certificate.
- `independent/A`, `independent/B`: two further reviews, each written from the bare set list
  without access to the files above. Three more exhaustive checkers (different algorithms),
  an exact replay of the arithmetic, explicit small chains, and the written proof of the gluing lemma.

## How to check

    python3 verifier/build_block.py certificate/extras_masks.txt certificate/block_masks.txt
    cc -O2 -o chk1 verifier/chk1.c && ./chk1 certificate/block_masks.txt 26 0 1
    python3 verifier/certify.py certificate/block_masks.txt 26 0 1

Expected: the rebuilt block is identical to the file; `nonconstant=0`,
`RESULT: PASS`, ports 16046 26499 26499 36686; and the JSON printed by
`certify.py` equals `certificate/certificate.json`.

## What was checked, and by what

- P for the block: five separately written exhaustive programs (C, Rust, C trie
  walk, two more C programs), each validated against a brute force over all
  triples on small families, each rejecting negative controls (an added
  superset of a member, an added set completing a sunflower, a duplicated line).
- Port counts: all five programs and two Python counts.
- Rate, floors and the 44-squaring certificate: three separate integer-only replays.
- Gluing lemma: two written proofs, brute-force tests on explicit 2 and 3 block
  chains of small families (including the 75-set family on the edges of K5),
  and an exact count showing that the 2-block join of this block has
  5,376,411,650 members and no non-constant intersection-equal triple (same for
  chains up to 12 blocks).

## What was not done

- No check by a human mathematician and no replay by a second party. The bound
  should carry the asterisk.
- The Lean proof is in preparation (see `LEAN.md` if present). Until it is in
  this bundle, nothing here is kernel-checked.
- The text of [DEGKM1997] was not compared line by line with the gluing lemma as
  stated here; the lemma is proved directly.

## How the 864 sets were found

Every single set that can be adjoined to the 104,866-set gluing part without
breaking P was enumerated exactly: 38,607 candidates. A compatible subfamily of
large Perron weight was then selected by parallel tempering (replica exchange
Monte Carlo) with delete and insert-with-eviction moves, first on each
one-empty-pendant side separately (all six runs ended at the same 420 sets per
side, against 310 for the previous record), then jointly.

## References

- [DEGKM1997] W. A. Deuber, P. Erdős, D. S. Gunderson, A. V. Kostochka, A. G. Meyer,
  Intersection statements for systems of sets, J. Combin. Theory Ser. A 79 (1997).
- [Cla2026], [DuC492026], [FultzC492026]: as cited on
  https://teorth.github.io/optimizationproblems/constants/49a.html
