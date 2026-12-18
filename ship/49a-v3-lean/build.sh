#!/bin/sh
# Build the 49a v3 Lean proof file by file and check its axioms.
# usage: LEAN_PATH=<Mathlib build of rev fc4f59e5 for Lean 4.36.0> sh build.sh
# (for example LEAN_PATH=$(cd <a lake project with that Mathlib> && lake env printenv LEAN_PATH))
# Or from lean/: lake build && lake env lean AxiomAudit.lean
set -eu
cd "$(dirname "$0")/lean"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/C49a"
export LEAN_PATH="$T:${LEAN_PATH:-}"
lean --version
for m in C49a/Defs C49a/Gluing C49a/Trie15 C49a/Data C49a/Automaton C49a/CheckBase C49a/Check0 C49a/Check1 C49a/Check2 C49a/Check3 C49a/Check4 C49a/Check5 C49a/Proof Challenge Solution AxiomAudit
do
  start=$(date +%s)
  lean -j 4 -o "$T/$m.olean" -i "$T/$m.ilean" "$m.lean" > "$T/log" 2>&1 || { cat "$T/log"; echo "FAILED: $m"; exit 1; }
  echo "built $m ($(( $(date +%s) - start )) s)"; cat "$T/log"
done
printf "import Solution\n#print axioms C49aSunflower.c49a_sunflower_lower_bound\n#check @C49aSunflower.c49a_sunflower_lower_bound\n#print C49aSunflower.recordBound\n" > "$T/PrintAxioms.lean"
lean "$T/PrintAxioms.lean"
echo "PASS: all modules compile; AxiomAudit's #guard_msgs fixes the axioms of c49a_sunflower_lower_bound to [propext, Classical.choice, Quot.sound]"
