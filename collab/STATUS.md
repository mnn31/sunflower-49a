REPLAY26-PASS
willk30's 26-state certificate replays independently: our two counters and their counter agree on all 21,952 counts, property P holds for every length, and Sturm isolation gives C_49 > 1.57059538467948451354 (20-digit floor; witness at R = 64); five negative controls fail as they should.
Their one-edge limit (3,005 words on edge 2 -> 0, other eleven four-state edges fixed) checks out with our own code: 4,148 remaining words, 1,143 disjoint conflicting pairs.
Lean Walk49: statement and data reviewed (definitions identical to ours, Data.lean equals the raw lists on all 100 edges); not built here, so #print axioms not run by us. Our earlier bounds (`collab/bound-r4/`, `collab/bound-p3/`) are superseded. Search on top of willk30's lists, including a 26-state search (single words, exchanges, plateau): no gain; their lists are a local optimum (see `collab/search/README.md`).

Details: `collab/REPLAY26.md`, `collab/REPLAY.md`, `collab/search/README.md`.
