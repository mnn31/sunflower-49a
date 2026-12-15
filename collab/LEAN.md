# Lean: from the two-port chain to k-state walks

Status: the general k-state argument and the four-state reduction are proved; the finite data
check for willk30's actual word lists is not yet in Lean.

Build: `cd lean && lake exe cache get && lake build` (Lean v4.36.0, Mathlib as pinned). The new
files are `lean/C49a/Walk.lean` and `lean/C49a/FourState.lean`, imported by `lean/C49a.lean`.
The existing statement `Challenge.lean` and its proof `Solution.lean` are unchanged and still
build. `#print axioms` for the new main theorems:

    C49aSunflower.FourState.four_state_lower_bound : [propext, Classical.choice, Quot.sound]
    C49aSunflower.Walk.family_isStrongSF            : [propext, Classical.choice, Quot.sound]
    C49aSunflower.Walk.card_endWalks_lower          : [propext, Classical.choice, Quot.sound]

No `sorry`, no `native_decide`, no new axioms.

## What is proved

`C49a/Walk.lean`, for any finite state set, label set, word families and one-point (or any)
start and end gadgets:

- `encFull_eq_of_interEq`: if an invariant R on ordered state triples satisfies
  `StartOK` (start triples allowed by the start gadget are in R), `StepOK` (from R, every step
  whose three words have equal pairwise intersections lands in R, and a step into a constant
  triple uses one label and one word) and `StopOK` (triples in R allowed by the end gadget are
  constant), then any three walks of the same length whose encoded sets have equal pairwise
  intersections are equal.
- `family_isStrongSF`, `card_family`: hence the encoded family is strongly sunflower-free and has
  exactly one set per walk.
- `cnt_zero`, `cnt_succ`: the number of walks ending in each state follows the k-state transfer
  recursion `cnt (k+1) t = sum over labels a into t of cnt k (src a) * |words a|`.
- `card_endWalks_lower` (Collatz-Wielandt): if 0 <= v <= V, lambda v <= M v entrywise and every
  state has a step into an end state, then #walks of length k+1 >= lambda^k (sum of v on start
  states) / V. This replaces the closed-form 2x2 Perron root of the old proof.
- `card_le_maxSunflowerFree_of_subset`, `endWalks_le_maxSunflowerFree`: the family sits on
  |start| + 24 k + |end| points, giving f(24 k + 2) >= #walks.

The opposite-port chain of the old proof is the special case with two states.

`C49a/FourState.lean`, willk30's four-state model (states 0..3, labels 0..11, one start bit, one
end bit, the 34-triple invariant):

- `startOK`, `stopOK`: proved (finite, by `simp`).
- `cw_nat`, `ret_nat`: the integer Collatz-Wielandt inequalities for v of about 10^22 and
  lambda = 50762.38807538765, by `decide`.
- `recordBound4_pow24_lt_lam4`: q^24 < lambda for q = 1.570595149478801, exactly.
- `four_state_lower_bound (D : Data)`: lambda^(1/24) <= C_49, 1.570595149478801 < C_49 and
  f(n) > 1.570595149478801^n for all large n, for every `Data`.

`Data` is: twelve families of subsets of `Fin 24` with the twelve sizes, plus `StepOK` for them.

## What remains

1. Build `Data` for the actual lists: the 12 word families as `Finset (Finset (Fin 24))`,
   their sizes, and `StepOK`. `StepOK` is the content of the 1,728 counts: for each of the
   ordered label triples whose source triple is in R, no compatible word triple may lead out of
   R, and steps into constant triples must be diagonal-only. The plan, as for `Block26`: split
   each word into core and the two 10-point pendant traces, reuse the H and X structure that
   `CoreMasks.lean` and `PairMatrix.lean` already exploit, and certify the cross-label triples
   with generated `decide` lemmas (no `native_decide`). The new edge lists (labels 4 to 11,
   78,594 words) are the bulk.
   Findings that shape this (computed, `collab/search/` session of 15 Dec):
   - every list is mostly "pure" pieces core x F x G with F, G the link (75) or deletion (46)
     traces of H, i.e. a host mask on 6 points glued with H at two points, exactly as in the
     base block. Hosts per label: 5, 7, 7, 8, 0, 0, 3, 3, 0, 5, 7, 0. Loose words: 132, 172,
     172, 388, 2635, 18, 107, 72, 10, 3919, 172, 20 (7,817 in all);
   - host-level check: among all ordered label triples that must have no compatible triple
     (destination outside R, or constant destination with different labels), the host
     families have none, and each host family is strongly sunflower-free. By the gluing-lemma
     argument (a compatible glued triple forces a compatible host triple), triples of three
     pure words are settled by these tiny host checks;
   - the remaining cases (at least one loose word) need the pair-matrix certificates of
     `Certificates.lean`, generalised to three lists; split per label pair, the largest pair
     matrix is labels 9 x 9 (3919^2 bits).
2. Optionally restate `Challenge.lean` with the four-state constant, so that `Solution.lean`
   proves `1.570595149478801 < C_49` with `four_state_lower_bound` applied to that `Data`.
3. Compare with willk30's local Lean draft of the gluing and transfer argument and merge the
   two developments; credit willk30 for the construction in all statements.
