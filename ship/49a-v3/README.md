READY

# 49a v3: C_49 > 1.571642688886 (ship bundle)

- `PROOF.md`: claim, construction, argument, checks, credits.
- `certificate/`: `automaton.txt` (10 states, 709 triples, 51 edges, 3,536 words) and `certificate.json`.
- `verifiers/`: three counters (`cnt49.c`, `cnt49b.c`, `indep/count_indep.c`), `rel49.py`, `cert49.py`, `verify49.sh` (full replay), `neg49.sh` (controls), `prov49.py`, `gen49_lean.py`.
- `controls/`: the tampered inputs; `logs/`: verification, controls, provenance, rate digits.
- `lean/Data.lean`: data for the Lean project of [NW2026-49a] (build is a follow-up).
- `TABLE_EDIT.md`, `PR_BODY.md`: the Markdown changes and PR text for teorth/optimizationproblems.

Replay: `sh verifiers/verify49.sh certificate/automaton.txt certificate/certificate.json`

Proofs and Lean formalization assisted with Claude (Anthropic).
