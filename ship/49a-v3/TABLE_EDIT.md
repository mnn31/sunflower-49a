# Table edits for teorth/optimizationproblems (Markdown only)

Certificate, verifiers and logs, pinned: https://github.com/mnn31/sunflower-49a/tree/b8d112cd91dca193f524eca465e4bf73381f8154/ship/49a-v3

## 1. constants/49a.md, lower-bound table (append one row at the end; change no other row)

    | $>1.571642688886$\* | \[GuptaC492026b\] | 10-state 15-bit walk automaton (Du's framework, Wright's relation format), 3,536 words; exact rate $\rho(M)^{1/15} = 1.5716426888865\ldots$; certificate checked by three counters and an integer sub-eigenvector, Lean follow-up |

## 2. constants/49a.md, references (add)

    - \[GuptaC492026b\] M. Gupta, *An exchange search on the 10-state 15-bit walk for 49a*, 18 Dec 2026, https://github.com/mnn31/sunflower-49a/blob/b8d112cd91dca193f524eca465e4bf73381f8154/ship/49a-v3/PROOF.md (certificate: https://github.com/mnn31/sunflower-49a/tree/b8d112cd91dca193f524eca465e4bf73381f8154/ship/49a-v3/certificate). Builds on \[DuC492026b\], \[NW2026-49a\] and \[KirC492026b\].

## 3. README.md, row 49, column "Best lower bound"

Replace only the starred value in that cell:

    1.570428740017865 ($>1.571642688886$\*)

## 4. progress.md, "Recent progress" (add at the top of the list)

    - 18 Dec 2026: 49a (Erdős-Szemerédi 3-sunflower-free capacity) lower bound improved to 1.571642688886* \[GuptaC492026b\].

Notes:
- The key `GuptaC492026b` follows the existing `GuptaC492026`; the master channel may change it.
- The star means minimal verification, as CONTRIBUTING defines it: the result is certified by
  our checkers but not yet by a Lean build.
- The 49a page text past the [UyaC492026] row was not read verbatim here, so match the exact
  cell style of the last rows ([KirC492026b], [DuC492026b], [NW2026-49a]) when pasting.
