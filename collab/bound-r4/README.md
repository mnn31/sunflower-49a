# C_49 > 1.570595192910229 (willk30's four-state chain, one list enlarged)

This is willk30's four-state construction (`../willk30-four-state/`) with a single change: the
list of edge label 4 (state 2 to state 0, willk30's `edge-20.txt`) grows from 2635 to 2744 words.
All other eleven lists are byte for byte willk30's. The construction, the invariant and the walk
model are entirely willk30's; only the label 4 list was re-optimised here.

## Files

- `edge-20.txt`: the new label 4 list (2744 sorted 24-bit words, one per line).
  SHA-256 b4956ae21855e498fc3852fcde03d677840d7684afcef1009a58dd326ca51a57.
- `added-20.txt` (114 words) and `removed-20.txt` (5 words): the change from willk30's
  `edge-20.txt` (2635 + 114 - 5 = 2744).
- `logs/counts_A_p1.txt`: counter A (spectral, `../replay/spec.c`), all 1728 ordered label
  triples; `logs/counts_A_p2.note`: the second prime gives the identical file.
- `logs/counts_B.txt`: counter B (trie descent, `../replay/trie.c`), all 1728 ordered triples.
- `logs/willk30_count.log`: willk30's own memoised counter (`count()` in their `verify.py`,
  driven by `../replay/third.py`) agrees with counter A on all 1728 triples.
- `logs/proof.log`: the exact replay (`../replay/proof.py`), RESULT: PASS.
- `logs/negative.log`: five negative controls on these lists, all FAIL; the true lists PASS.

## Result

New transfer matrix (only entry M[2][0] changes, 2635 to 2744):

    M = [[26497, 16048,    18,     0],
         [36688, 26497,     0,     0],
         [ 2744,    20, 10457,  9088],
         [   10,     0, 29869, 26497]]

- characteristic polynomial x^4 - 89948 x^3 + 2077242526 x^2 - 4483436040620 x + 603679535742057
- Perron root rho = 50762.42176478813474120143861... (exactly one real root in
  (q^24, (q + 10^-15)^24), none above, by Sturm sequences in exact rationals)
- rate rho^(1/24) = 1.57059519291022962708829884348667...
- certified: **C_49 > 1.570595192910229**
- gain over willk30's 1.570595149478801: 4.343e-8; over our record 1.570593862443117: 1.330e-6

Every check in `proof.py` passes on these lists: the two counters agree on all 1728 triples; the
34-triple invariant is closed; no reachable non-constant triple survives the end bit; every step
into a constant triple is diagonal-only; the transfer identity holds for k = 0..140; M is
irreducible; the finite certificate holds at R = 45 squarings.

## How it was found

Exchange search (`../search/`): `cand.c` scans all 2^24 words per label for candidates with at
most a few conflicting triples, `conf.c` lists those conflicts, and `round.py` merges exchanges
(remove a few words, add more valuable ones) with positive first-order value. Four rounds from
willk30's lists ended in this state; a fifth round found nothing.

## Reproduce (from the repository root)

    python3 -I collab/replay/prep.py collab/willk30-four-state certificate/block_masks.txt LISTS
    cp collab/bound-r4/edge-20.txt LISTS/L04.txt
    cc -O3 -march=native -fopenmp -o spec collab/replay/spec.c
    cc -O3 -march=native -o trie collab/replay/trie.c
    ./spec 2305843009213692799 LISTS/L00.txt ... LISTS/L11.txt > A.txt
    ./trie 24 LISTS/L00.txt ... LISTS/L11.txt > B.txt
    python3 -I collab/replay/proof.py LISTS A.txt B.txt --q 1.570595192910229
    sh collab/replay/negative.sh ./spec LISTS WORKDIR collab/replay/proof.py 1.570595192910229

Proofs and Lean formalization assisted with Claude (Anthropic).
