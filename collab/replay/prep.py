#!/usr/bin/env python3
"""Split willk30's four-state certificate into the 12 edge-label lists (one decimal 24-bit word per
line) and check how its base block relates to our published block.

Usage: python3 -I prep.py CERT_DIR OUR_BLOCK OUTDIR
Label table (README of the certificate): label -> (from, to, source)
  0..3: base.txt grouped by x mod 4, word = x // 4 ; 4..11: edge files.
"""
import sys, os, hashlib

LABELS = [  # (label, from, to, source)
    (0, 0, 1, 0), (1, 1, 1, 1), (2, 0, 0, 2), (3, 1, 0, 3),
    (4, 2, 0, "edge-20.txt"), (5, 0, 2, "edge-02.txt"), (6, 2, 2, "edge-22.txt"),
    (7, 2, 3, "edge-23.txt"), (8, 3, 0, "edge-30.txt"), (9, 3, 2, "edge-32.txt"),
    (10, 3, 3, "edge-33.txt"), (11, 2, 1, "edge-21.txt"),
]


def ints(path):
    with open(path) as f:
        return [int(t) for t in f.read().split()]


def main():
    cert, ours, out = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    base = ints(os.path.join(cert, "base.txt"))
    assert len(base) == len(set(base)), "duplicate in base"
    assert all(0 <= x < 1 << 26 for x in base)
    # consistency of the label table with the port semantics: x = b0 + 2*b1 + 4*w,
    # b0 = left port = source state, next state = 1 - b1.
    for lab, fr, to, src in LABELS[:4]:
        b0, b1 = src & 1, src >> 1
        assert fr == b0 and to == 1 - b1, (lab, fr, to, src)
    lists = {}
    for lab, fr, to, src in LABELS:
        if isinstance(src, int):
            w = [x >> 2 for x in base if x & 3 == src]
        else:
            w = ints(os.path.join(cert, src))
        assert len(w) == len(set(w)), f"duplicate in label {lab}"
        assert all(0 <= x < 1 << 24 for x in w), f"range label {lab}"
        lists[lab] = sorted(w)
        with open(os.path.join(out, f"L{lab:02d}.txt"), "w") as f:
            f.write("".join(f"{x}\n" for x in lists[lab]))
    for lab, fr, to, src in LABELS:
        print(f"label {lab:2d}: {fr}->{to} words {len(lists[lab])}")
    # relation to our block
    our = ints(ours)
    added, removed = ints(os.path.join(cert, "added.txt")), ints(os.path.join(cert, "removed.txt"))
    so, sb = set(our), set(base)
    print("our block:", len(our), "sha256", hashlib.sha256(open(ours, "rb").read()).hexdigest())
    print("base minus ours:", len(sb - so), " ours minus base:", len(so - sb))
    print("added == base-ours:", set(added) == sb - so, " removed == ours-base:", set(removed) == so - sb)
    rec = "".join(f"{x}\n" for x in sorted((sb - set(added)) | set(removed)))
    print("reconstruction sha256:", hashlib.sha256(rec.encode()).hexdigest())
    # the 2x2 counts of the base, in our convention N[b0][b1]
    N = [[0, 0], [0, 0]]
    for x in base:
        N[x & 1][(x >> 1) & 1] += 1
    print("base ports N00 N01 N10 N11:", N[0][0], N[0][1], N[1][0], N[1][1])
    # pendant structure of the changed sets (core = bits 0..5, u = bits 6..15, v = bits 16..25)
    def parts(x):
        return x & 63, (x >> 6) & 1023, x >> 16
    for name, S in (("added", sb - so), ("removed", so - sb)):
        kinds = {}
        for x in S:
            c, u, v = parts(x)
            k = ("core" if c else "nocore", "u" if u else "-", "v" if v else "-", x & 3)
            kinds[k] = kinds.get(k, 0) + 1
        print(name, sorted(kinds.items()))


if __name__ == "__main__":
    main()
