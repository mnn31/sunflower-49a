#!/usr/bin/env python3
"""Edit an automaton file. usage: python3 -I autedit.py IN OUT [--rel RFILE] [-i a x]... [+i a x]...
-i a x removes word x from edge i->a; +i a x adds it (creating the edge if needed);
--rel replaces the relation by the triples in RFILE. Edges are written in (i,a) order."""
import sys
def read(p):
    tok = open(p).read().split(); it = iter(tok)
    n = int(next(it)); nt = int(next(it))
    R = [tuple(int(next(it)) for _ in range(3)) for _ in range(nt)]
    E = {}
    for _ in range(int(next(it))):
        i, a, c = int(next(it)), int(next(it)), int(next(it))
        E[i, a] = [int(next(it)) for _ in range(c)]
    return n, R, E
def write(p, n, R, E):
    with open(p, "w") as f:
        f.write(f"{n}\n{len(R)}\n")
        for t in sorted(R): f.write("%d %d %d\n" % t)
        es = [k for k in sorted(E) if E[k]]
        f.write(f"{len(es)}\n")
        for k in es: f.write(f"{k[0]} {k[1]} {len(E[k])} " + " ".join(map(str, sorted(E[k]))) + "\n")
if __name__ == "__main__":
    a = sys.argv[1:]; n, R, E = read(a[0]); out = a[1]; a = a[2:]
    while a:
        op = a.pop(0)
        if op == "--rel":
            R = [tuple(map(int, l.split())) for l in open(a.pop(0)) if l.strip()]
        elif op == "--n":
            n = int(a.pop(0))
        elif op in ("-", "+"):
            i, b, x = int(a.pop(0)), int(a.pop(0)), int(a.pop(0))
            if op == "-": E[i, b].remove(x)
            else:
                assert x not in E.get((i, b), []); E.setdefault((i, b), []).append(x)
        else:
            raise SystemExit("bad op " + op)
    write(out, n, R, E)
