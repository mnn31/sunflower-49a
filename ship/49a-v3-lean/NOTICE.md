# Notice

This package adapts G. Du's `c49a-sunflower-capacity` (commit
a7563fdafec40418d496b1ec5aed1db43f855763, CC BY-NC-SA 4.0), itself adapting Will
Kirschenman's `optimization-certificates` (commit 44f4759345d070c369faa4b25e743f8c84701044,
`Lean/` CC BY-NC-SA 4.0, `Replay/` MIT, base edge lists with Manan Gupta's CC0 1.0 notice).
Du's upstream notices are reproduced unchanged in `THIRD_PARTY_NOTICES-upstream.md`; the
CC BY-NC-SA 4.0 text is in `LICENSE`.

Changes in this adaptation (2026-12-17):
- `lean/C49a/Data.lean`: regenerated from `witness/automaton.txt` (all 2,593 of Du's edge
  words kept; 664 words and 9 edges added; allowed relation replaced by a 715-triple relation)
  and a new integer certificate.
- `lean/Challenge.lean`, `lean/C49a/Defs.lean`, `lean/C49a/Proof.lean`: bound literal
  1571634061627 → 1571635112267 (no other change).
- `lean/formalization.yaml`: updated description and AI-assistance note.
- New files `witness/`, `checkers/`, `negative-controls/`, `inputs/` extraction scripts,
  `replay.sh`: written with AI assistance (Claude, Anthropic), released under CC BY-NC-SA 4.0
  as part of this adaptation.
