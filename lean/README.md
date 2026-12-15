# A lower bound for the Erdős-Szemerédi 3-sunflower-free capacity

Let `f(n)` be the largest size of a family of subsets of an `n`-point set with no three distinct
members `A`, `B`, `C` such that `A ∩ B = A ∩ C = B ∩ C`, and let `C_49 = limsup f(n)^(1/n)`
(constant 49a in the [table of optimization constants](https://teorth.github.io/optimizationproblems/constants/49a.html)).
This project proves in Lean 4 with Mathlib:

```
(26499 + sqrt(16046 * 36686))^(1/24) ≤ C_49,
1.570593862443117 < C_49,
f(n) > 1.570593862443117^n for all sufficiently large n.
```

The statement is in `Challenge.lean` (theorem `C49aSunflower.c49a_sunflower_lower_bound`); it is
the statement of M. Fultz's `Challenge.lean` with the new transfer matrix
`[[26499, 16046], [36686, 26499]]` and the new decimal. The definitions `IsThreeSunflower`,
`maxSunflowerFree` and `sunflowerCapacity` are unchanged.

## The block

A set of the block is a triple `(c, u, v)`: a six-bit core `c` (bit 0 is the left port, bit 1 the
right port) and two ten-bit traces `u`, `v` on the two pendants. The block has 105,730 sets on 26
points:

- the pure gluing part of G. Du's block, 104,866 sets: his 27-set family `X` on eight points with
  a copy of the 121-set family `H` on eleven points attached at each of two points;
- 864 extra sets, listed in `extras/extras_masks.txt` and in `C49a/Extras.lean`.

The port counts are `(N00, N01, N10, N11) = (16046, 26499, 26499, 36686)`. The family is strongly
sunflower-free: `A ∩ B = A ∩ C = B ∩ C` implies `A = B = C` for all members, repetitions allowed.
Gluing copies at opposite ports gives `1^T M^k 1` sets on `24 k + 2` points, and the Perron root of
`M` is `26499 + sqrt(16046 * 36686)`.

Proved in Lean, in `C49a/Block26.lean`: `block26_strongSF`, `block26_sperner`,
`block26_port_00`, `block26_port_01`, `block26_port_10`, `block26_port_11` and
`card_block26Family` (the block has 105,730 sets).

## Files

- `Challenge.lean`: the statement with `sorry` (imports only Mathlib). This is the file to read.
- `Solution.lean`: the same statement, proved.
- `C49a/Defs.lean`, `C49a/Gluing.lean`, `C49a/Asymptotics.lean`: definitions, opposite-port
  gluing, chains and the passage to the limit.
- `C49a/CoreMasks.lean`: the lists `X` and `H` with the finite checks for the pure gluing part.
- `C49a/PairMatrix.lean`: sets of ordered pairs of list positions stored as one natural number.
- `C49a/Walk.lean`: edge-labelled walks on any finite state graph (generalises the two-port chain):
  local invariant to strong sunflower-freeness, exact walk counts, Collatz-Wielandt growth.
- `C49a/FourState.lean`: willk30's four-state construction, proved conditionally on its word
  lists satisfying the local step condition (see `../collab/LEAN.md`).
- `C49a/Extras.lean`: the extra sets and the counts (generated).
- `C49a/Certificates.lean`: the finite checks for the extra sets.
- `C49a/Block26.lean`: the block, strong sunflower-freeness and the port counts.
- `scripts/generate.py`, `scripts/templates/`: the generator for the data-dependent files.
- `extras/extras_masks.txt`: the extra sets, one per line as `mask c u v`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## Building

```bash
lake exe cache get
lake build
```

Lean `v4.36.0`, Mathlib at the revision pinned in `lakefile.toml`. Without the Mathlib build, a
clean build of this project takes about half a minute on two cores and about 4 GB of memory; the
largest single step is `C49a/Certificates.lean` (about 3 GB). The only warning is the `sorry`
placeholder in `Challenge.lean`. The main theorem depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only; `native_decide` is not used.

## How the extra sets are handled

Take three members with equal pairwise intersections. By symmetry of that relation, the extra
sets among them may be put first, so there are four cases.

- No extra set. This is the gluing argument of Du's proof.
- Three extra sets (`cert_eee`). For a list of sets and a fixed mask `y`, the ordered pairs
  `(i, j)` of positions such that `y` and the two listed masks have equal pairwise intersections
  form a conjunction, over the bit positions, of one precomputed pair matrix per position: the
  two masks agree at the positions in `y` and are not both set at the others. A pair matrix is
  one natural number with bit `i * N + j` for the pair `(i, j)`. For an extra set `(c, u, v)` the pairs for
  the core, the first pendant and the second pendant are combined by a bitwise `and`, and the
  result must be the single diagonal pair of the set itself. The matrices depend only on the
  value of `c`, `u` or `v`, so the kernel computes each of them once.
- Two extra sets and one set `(x, m₁, m₂)` of the gluing part (`cert_eem`). The same matrices
  are used with the main set in the role of `y`; for each `x` in `X` a bitwise `or` over the
  admissible `m₁` and over the admissible `m₂` is taken first. The result must be zero.
- One extra set `(c, u, v)` and two sets of the gluing part (`cert_emm`). If `u` or `v` is empty,
  the two traces of the main sets on that pendant would be disjoint, but any two members of `H`
  meet outside the root. Otherwise, for every ordered pair of elements of `X`, either the cores
  fail or one of the pendants has no admissible pair of members of `H`; the latter is read off a
  pair matrix over `H`.

The second check, applied to a set taken three times, shows that no extra set belongs to the
gluing part, and the first check shows that the extra sets are distinct. All checks are closed terms evaluated by the
Lean kernel (`decide +kernel`).

## A different list of extra sets

Nothing is edited by hand when the list changes:

```bash
python3 scripts/generate.py extras/extras_masks.txt
lake build
```

The script writes `C49a/Extras.lean` and fills the four port counts and the decimal into
`C49a/Defs.lean`, `C49a/Asymptotics.lean` and `Challenge.lean` from the templates. The decimal is
the largest `k / 10^15` whose 24th power is below the Perron root, found with integer arithmetic.
The build fails if the new list together with the gluing part is not strongly sunflower-free or
if a count is wrong. The script is not trusted: Lean checks everything it writes.

This was tried on altered lists, in a copy of the project. Adding `(63, 719, 0)` makes
`cert_eee` fail, adding `(25, 974, 285)` makes `cert_emm` fail, the two-element list
`(31, 0, 699)`, `(27, 0, 751)` makes `cert_eem` fail, and adding the set `(5, 1023, 0)` of
Fultz's block makes `cert_eee` and `cert_eem` fail. Removing one extra set gives a project that
builds, with 105,729 sets and the smaller bound.

The pair matrices have `N^2` bits for `N` extra sets. A much longer list may need more memory, or
the first check split over several theorems.

## Not formalized

- That the bound is the best one for this block (the choice of ports), and anything about how
  the extra sets were found.
- The finite certificate for one explicit dimension. The Lean proof gives the limit statement
  and the statement for all sufficiently large `n` instead.
- The comparator was not run. `Solution.lean` does not import `Challenge.lean`; the two
  statements were compared by elaborating a copy of `Challenge.lean` against the proved theorem.

## Provenance and licence

This is an adaptation of two earlier Lean developments:

- G. Du, [c49a-sunflower-capacity](https://github.com/math-optimization-problems/c49a-sunflower-capacity),
  commit `b5b9c627d75096ccbfd5288ec94977cd78437add`: the block design, the lists `X` and `H`, the
  gluing argument and the passage to the limit.
- Mitchel Fultz, [c49a-sunflower-capacity](https://github.com/fitchmultz/c49a-sunflower-capacity),
  commit `313ca1236facb932f250767ff0053792955f41f3`: the adaptation of Du's proof to an
  augmented block. The Lean files here start from this copy, which adapts Du's repository at
  commit `9ce18c618dca636f3bbdf02f5304ba8b5ff20489`.

`C49a/Gluing.lean` is Fultz's file with punctuation changes only. `C49a/Defs.lean`,
`C49a/Asymptotics.lean` and `Challenge.lean` are his files with new numbers. `C49a/CoreMasks.lean`
and `C49a/Block26.lean` keep the parts on the pure gluing block and replace the rest.
`C49a/PairMatrix.lean`, `C49a/Certificates.lean`, `C49a/Extras.lean` and `scripts/` are new.

The family `H` is the 121-set family of
[sunflower-lower-bound](https://github.com/joshua17-create/sunflower-lower-bound). Opposite-port
gluing is Lemma 4.4 of Deuber, Erdős, Gunderson, Kostochka and Meyer, *Intersection statements
for systems of sets*, J. Combin. Theory Ser. A 79 (1997).

Both sources are licensed under CC BY-NC-SA 4.0. This adaptation is licensed under the same
licence, see `LICENSE`.

Proofs and Lean formalization assisted with Claude (Anthropic).
