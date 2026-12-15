# Search for further gains on the four-state chain

Nothing here is a result until it passes two separately written exhaustive checkers and an exact
integer replay (`collab/replay/`).

## Sensitivity

Rate gained per extra word on each edge (first order, from the Perron vectors of M):

| label | edge | gain per word |
|---:|---|---:|
| 0 | 0 -> 1 | 9.7e-7 |
| 1 | 1 -> 1 | 6.4e-7 |
| 2 | 0 -> 0 | 6.4e-7 |
| 3 | 1 -> 0 | 4.3e-7 |
| 5 | 0 -> 2 | 5.9e-8 |
| 11 | 2 -> 1 | 6.0e-10 |
| 4 | 2 -> 0 | 4.0e-10 |
| 8 | 3 -> 0 | 1.5e-10 |
| 7, 6, 10, 9 | 2->3, 2->2, 3->3, 3->2 | 1e-11 to 5e-11 |

So one more base word is worth about as much as the whole 4th to 6th decimal noise, and the
entry edge 0 -> 2 (18 words) is the most valuable of the new edges by two orders of magnitude.

## Single-word extension scan (`cand.c`)

For each label a and every 24-bit word x, decides whether adding x to list a keeps the local
step condition with the same 34-triple invariant. It uses the transpose of the rank-2 transform
of `collab/replay/spec.c`: for a fixed pair of lists (b, c) the number of compatible (y, z) for
x is computed for all 2^24 words x at once. Plus a superset table for triples that use x twice.
Positive control: words removed from the lists must be found again.

Result (`scan_real.log`): **no single word can be added to any of the 12 lists.** willk30's
lists are saturated for one-word additions with the current invariant. The control
(`scan_control.log`, `control_removed.txt`: 65 words removed from labels 3, 5, 6, 9) finds all 65
removed words again. The scan takes about 35 s.

So any further gain needs one of:
1. exchanges (remove some words, add more), e.g. parallel tempering over admissible words with
   the transform tables above giving all admissible additions in one pass;
2. a larger invariant: allow new reachable state triples (each new triple adds conditions, but
   may unlock words that are now blocked only by a currently unreachable destination);
3. more states, or a different base block.

## Exchanges (`conf.c`, `round.py`, `rounds.sh`, `ploop.sh`)

`cand.c` with `CAND_T=T` lists every word whose addition breaks at most T triples, and `conf.c`
names the existing words in each broken triple (its counts match the transform on all 83,655
candidates). `round.py` then merges exchanges: remove one existing word, add the compatible
candidates it frees, keep it if the first-order value goes up. Every triple with two or three new
words is checked exactly against the current state; the output is re-verified from scratch.

- Other routes tried first, none profitable: entry and new edges (0 -> 3, 1 -> 3, 1 -> 2,
  3 -> 1) have no direct candidates; base-for-entry swaps reach at best 0.67 of break-even; the
  greatest invariant for the current lists is the 34-triple R itself (`maxinv.py`).
- Four exchange rounds from willk30's lists (then none): label 4 grows 2635 -> 2744. Verified
  by counters A (two primes) and B, willk30's own counter, `proof.py` and the negative controls:
  **C_49 > 1.570595192910229**, see `../bound-r4/`.
- `--multi` (one candidate may remove several words) finds nothing more from there.
- `--plateau SEED` also accepts value-neutral swaps (for example a label 0 word for another) in
  random order, to leave the local optimum; the next scan then finds new improving moves. Three
  such steps from `bound-r4` changed labels 0, 4, 6, 11 and, fully re-verified, give
  **C_49 > 1.570595213541090** (`../bound-p3/`). Later plateau steps only cycle the same neutral
  swaps and plain rounds find nothing: a local optimum for these move types.

## After willk30's 26-state certificate (C_49 > 1.57059538467948451354)

- Our p3 lists 0, 6, 11 combined with willk30's 3,005-word list on edge 2 -> 0: not admissible
  (four-state `proof.py`: 30 non-diagonal steps into constant triples, end bits fail).
- From willk30's four-state state (their list 5 with the other original lists; our `proof.py`
  confirms their rate 1.5705952969061209575...): exchange rounds find nothing; plateau steps find
  5 direct additions to the 2 -> 2 list (first order +1.8e-10), then only neutral cycling.
- Those 5 words are NOT admissible in the 26-state graph: the 2 -> 2 list is reused on the loops
  at states 4, 6, ..., 24, where far more state triples are reachable (`proof26.py`: 17,576
  ordered triples reachable, end bits fail, 1,083 non-diagonal steps). So no joint gain.
- First-order value of one word per 26-state list at willk30's optimum: base lists 0, 1, 3, 4:
  4e-7 to 1e-6 (saturated); list 2 (0 -> 2): 7e-8; list 5: 4e-10 (proved maximal for that edge);
  lists 11 to 27: 2e-11 down to 1e-17.

## 26-state search (`scan26.py`, `conf26.c`, `round26.py`, `rounds26.sh`)

The four-state tools rebuilt on the 26-state invariant: bad list patterns come from the reachable
ordered state triples (same closure as `proof26.py`), candidates from `excl` (both primes), and the
exchange step uses the 26-state Perron sensitivities.

- Positive control: removing 10 words from each of lists 11 and 13 of willk30's data, the scan finds
  exactly those 20 words and one round puts both lists back exactly.
- Single words: the full scan of all 28 lists of willk30's data finds 0 admissible words for every
  list (every list is saturated).
- Exchanges (remove up to 6 conflicting words, add the new one): 321,262 words outside their list
  have 1 to 6 conflicts; no exchange has positive first-order gain (round 1: removed 0, added 0).
- Plateau (neutral swaps allowed, 3 seeds): the only move is a zero-gain swap inside list 9
  (9060367 out, 1359887 in). A full rescan from the swapped lists again finds 0 admissible words in
  every list and only another neutral swap in list 9.
- So willk30's 26-state lists are a local optimum for single word additions, small exchanges and
  neutral plateau moves.
