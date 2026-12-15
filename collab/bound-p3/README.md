# C_49 > 1.570595213541090 (willk30's four-state chain, four lists re-optimised)

This is willk30's four-state construction (`../willk30-four-state/`) with four of its twelve word
lists changed by exchange search. The construction, the 34-triple invariant and the walk model
are entirely willk30's. It improves `../bound-r4/` (1.570595192910229).

| label | edge | willk30 | here | added | removed |
|---:|---|---:|---:|---:|---:|
| 0 | 0 -> 1 (base, x mod 4 = 0) | 16048 | 16048 | 27 | 27 |
| 4 | 2 -> 0 (`edge-20.txt`) | 2635 | 2795 | 165 | 5 |
| 6 | 2 -> 2 (`edge-22.txt`) | 10457 | 10465 | 8 | 0 |
| 11 | 2 -> 1 (`edge-21.txt`) | 20 | 20 | 19 | 19 |

The other eight lists are byte for byte willk30's. Labels 0 and 11 keep their sizes: their
swaps change no entry of M but make room for the additions to labels 4 and 6.

## Files

- `L00.txt`, `L04.txt`, `L06.txt`, `L11.txt`: the changed lists, sorted 24-bit words (for label 0,
  the word w stands for the base entry 4w), in the format of `../replay/prep.py`.
  SHA-256 in `SHA256SUMS`.
- `added-LNN.txt`, `removed-LNN.txt`: the change from willk30's list NN.
- `logs/counts_A_p1.txt`, `logs/counts_A_p2.note`: counter A (spectral) with two primes, identical.
- `logs/counts_B.txt`: counter B (trie descent), identical to counter A on all 1728 triples.
- `logs/willk30_count.log`: willk30's own counter (`count()` in their `verify.py`) agrees too.
- `logs/proof.log`: the exact replay, RESULT: PASS.
- `logs/negative.log`: five negative controls on these lists, all FAIL; the true lists PASS.

## Result

    M = [[26497, 16048,    18,     0],
         [36688, 26497,     0,     0],
         [ 2795,    20, 10465,  9088],
         [   10,     0, 29869, 26497]]

- characteristic polynomial x^4 - 89956 x^3 + 2077877536 x^2 - 4495527424152 x + 627056557288155
- Perron root rho = 50762.43776798397419649335262148... (exactly one real root in
  (q^24, (q + 10^-15)^24), none above, by Sturm sequences in exact rationals)
- rate rho^(1/24) = 1.57059521354109016820871054538449...
- certified: **C_49 > 1.570595213541090**
- gain over willk30's 1.570595149478801: 6.406e-8; over our record 1.570593862443117: 1.351e-6

Every check in `proof.py` passes: the counters agree on all 1728 triples; the invariant is
closed; no reachable non-constant triple survives the end bit; every step into a constant triple
is diagonal-only; the transfer identity holds for k = 0..140; M is irreducible; the finite
certificate holds at R = 46 squarings (one more than willk30's 45, because the margin above q is
smaller).

## How it was found

From `../bound-r4/`, `round.py --plateau` (`../search/ploop.sh`) also accepts value-neutral swaps
(a label 0 word for another, a label 11 word for another) and then rescans; three such steps
opened new additions to labels 4 and 6. After that the plateau steps only cycle the same neutral
swaps, and plain exchange rounds find nothing: this is a local optimum for these move types.

## Reproduce (from the repository root)

    python3 -I collab/replay/prep.py collab/willk30-four-state certificate/block_masks.txt LISTS
    cp collab/bound-p3/L00.txt collab/bound-p3/L04.txt collab/bound-p3/L06.txt collab/bound-p3/L11.txt LISTS/
    cc -O3 -march=native -fopenmp -o spec collab/replay/spec.c
    cc -O3 -march=native -o trie collab/replay/trie.c
    ./spec 2305843009213692799 LISTS/L00.txt ... LISTS/L11.txt > A.txt
    ./trie 24 LISTS/L00.txt ... LISTS/L11.txt > B.txt
    python3 -I collab/replay/proof.py LISTS A.txt B.txt --q 1.570595213541090 --R 46
    sh collab/replay/negative.sh ./spec LISTS WORKDIR collab/replay/proof.py 1.570595213541090 46

Proofs and Lean formalization assisted with Claude (Anthropic).
