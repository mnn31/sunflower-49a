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
