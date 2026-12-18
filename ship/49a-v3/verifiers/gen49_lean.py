#!/usr/bin/env python3
"""Write C49a/Data.lean in the format of Du's / Wright's Lean project (own code).
usage: python3 -I gen49_lean.py AUT CERT.json > Data.lean
Each edge's words become a binary trie on the 15 bits, low bit first (.node lo hi, .leaf at
depth 15, .empty for no words); the relation becomes a bit mask at (i*10+j)*10+k."""
import sys, json


def read(path):
    tok = list(map(int, open(path).read().split())); p = 0
    n = tok[p]; nt = tok[p + 1]; p += 2
    R = [tuple(tok[p + 3 * t:p + 3 * t + 3]) for t in range(nt)]; p += 3 * nt
    ne = tok[p]; p += 1
    E = {}
    for _ in range(ne):
        i, a, c = tok[p:p + 3]; p += 3
        E[i, a] = sorted(tok[p:p + c]); p += c
    return n, R, E


def trie(ws, d=0):
    if not ws:
        return ".empty"
    if d == 15:
        return ".leaf"
    return "(.node %s %s)" % (trie([w for w in ws if not w >> d & 1], d + 1),
                              trie([w for w in ws if w >> d & 1], d + 1))


def main():
    n, R, E = read(sys.argv[1]); C = json.load(open(sys.argv[2]))
    assert n == 10 and C["n"] == 10
    mask = sum(1 << ((i * 10 + j) * 10 + k) for i, j, k in set(R))
    es = sorted(e for e in E if E[e])
    out = ["module\n\npublic import C49a.Trie15\n\n@[expose] public section\n\nnamespace C49aSunflower.Data\n\n"
           "open C49aSunflower.Trie15\n\nabbrev State := Fin 10\n",
           f"def allowedMask : ℕ := {mask}\n",
           "def allowedB (i j k : State) : Bool := allowedMask.testBit ((i.val * 10 + j.val) * 10 + k.val)\n",
           "def allowed (i j k : State) : Prop := allowedB i j k = true\n",
           "instance (i j k : State) : Decidable (allowed i j k) := by unfold allowed; infer_instance\n"]
    out += [f"def e_{i}_{a} : BitTrie := {trie(E[i, a])}\n" for i, a in es]
    out.append("def edge (i j : State) : BitTrie :=\n  match i.val, j.val with\n"
               + "".join(f"  | {i}, {a} => e_{i}_{a}\n" for i, a in es) + "  | _, _ => .empty\n")
    out.append("def M (i j : State) : ℕ :=\n  match i.val, j.val with\n"
               + "".join(f"  | {i}, {a} => {len(E[i, a])}\n" for i, a in es) + "  | _, _ => 0\n")
    out.append("def finish (i : State) : ℕ := if i.val < 2 then 1 else 0\n")
    out.append("def subEig (i : State) : ℕ :=\n  match i.val with\n"
               + "".join(f"  | {i} => {v}\n" for i, v in enumerate(C["subEig"])) + "  | _ => 0\n")
    out += [f"def {k} : ℕ := {C[k]}\n" for k in ("P_num", "Q_den", "K0_init", "D_init", "bound_num", "bound_den")]
    out.append("end C49aSunflower.Data\n")
    sys.stdout.write("\n".join(out))


main()
