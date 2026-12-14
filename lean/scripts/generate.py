#!/usr/bin/env python3
"""Generate the data-dependent Lean files from a list of extra sets.

Usage (from the directory that holds lakefile.toml):

    python3 scripts/generate.py PATH/TO/extras_masks.txt

Input: one extra set per line as "mask c u v" (or "c u v"), '#' starts a comment.
A set is (c, u, v): c is the 6-bit core (bit 0 = left port, bit 1 = right port),
u and v are the 10-bit traces on the two pendants, mask = c | u << 6 | v << 16.

Output:
  C49a/Extras.lean        the list (in chunks) and the port counts
  C49a/Defs.lean          from scripts/templates/Defs.lean.in
  C49a/Asymptotics.lean   from scripts/templates/Asymptotics.lean.in
  Challenge.lean          from scripts/templates/Challenge.lean.in

Nothing else depends on the list. After running, `lake build` checks the new block:
the certificates in C49a/Certificates.lean are evaluated by the Lean kernel on the
new list, and the build fails if the list is not strongly sunflower-free together
with the pure gluing part, or if a count is wrong.

Standard library only.
"""
import hashlib
import math
import os
import sys

CHUNK = 32

# The pure gluing part: Du's 27 host masks (bit 0, bit 1 = pendant attachment bits,
# bits 2..7 = core) and the sizes of the two pendant classes of the 121-set family H.
X = [3, 30, 46, 53, 57, 77, 85, 90, 102, 105, 114, 124, 141, 150, 153, 165, 170, 178, 188,
     198, 202, 209, 220, 225, 236, 244, 248]


def h_count(bit):
    return 46 if bit else 75


def read_extras(path):
    out = []
    for line in open(path):
        line = line.split('#')[0].strip()
        if not line:
            continue
        f = [int(t) for t in line.split()]
        if len(f) == 4:
            mask, c, u, v = f
            if mask != c | (u << 6) | (v << 16):
                sys.exit(f"inconsistent line: {line}")
        elif len(f) == 3:
            c, u, v = f
        else:
            sys.exit(f"cannot parse line: {line}")
        if not (0 <= c < 64 and 0 <= u < 1024 and 0 <= v < 1024):
            sys.exit(f"out of range: {line}")
        out.append((c, u, v))
    out.sort(key=lambda t: t[0] | (t[1] << 6) | (t[2] << 16))
    if len(set(out)) != len(out):
        sys.exit("repeated set")
    return out


def record_bound(n00, n01, n10, n11):
    """Largest k with (k / 10^15)^24 < (a + d + sqrt((a - d)^2 + 4 b c)) / 2,
    where a = n01, b = n00, c = n11, d = n10 (exact integer arithmetic)."""
    a, b, c, d = n01, n00, n11, n10
    disc = (a - d) ** 2 + 4 * b * c
    s = 10 ** 360

    def below(k):
        left = 2 * k ** 24 - (a + d) * s
        return left < 0 or left * left < disc * s * s

    lo, hi = 10 ** 15, 2 * 10 ** 15
    assert below(lo) and not below(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if below(mid):
            lo = mid
        else:
            hi = mid
    return lo


def render(template, values):
    text = open(template, encoding='utf-8').read()
    for key, val in values.items():
        text = text.replace('@@' + key + '@@', str(val))
    if '@@' in text:
        sys.exit(f"unfilled placeholder in {template}")
    return text


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    src = sys.argv[1]
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(here)
    extras = read_extras(src)
    digest = hashlib.sha256(open(src, 'rb').read()).hexdigest()

    main_counts = [0, 0, 0, 0]
    for x in X:
        main_counts[2 * ((x >> 2) & 1) + ((x >> 3) & 1)] += h_count(x & 1) * h_count((x >> 1) & 1)
    extra_counts = [0, 0, 0, 0]
    for c, _, _ in extras:
        extra_counts[2 * (c & 1) + ((c >> 1) & 1)] += 1
    n = [m + e for m, e in zip(main_counts, extra_counts)]
    rec = record_bound(*n)

    chunks = [extras[i:i + CHUNK] for i in range(0, len(extras), CHUNK)]

    def fmt(chunk):
        return '[' + ', '.join(f'({c}, {u}, {v})' for c, u, v in chunk) + ']'

    lines = []
    lines.append('module')
    lines.append('')
    lines.append('/-!')
    lines.append('# The extra sets of the block (generated file)')
    lines.append('')
    lines.append('Written by `scripts/generate.py`; do not edit by hand.')
    lines.append(f'Source: `{os.path.basename(src)}`, SHA-256 `{digest}`.')
    lines.append(f'{len(extras)} sets `(c, u, v)`: `c` is the core mask, `u` and `v` are the traces on the')
    lines.append('two pendants. The list is sorted by `c + 2^6 u + 2^16 v` and cut into chunks.')
    lines.append('-/')
    lines.append('')
    lines.append('@[expose] public section')
    lines.append('')
    lines.append('namespace C49aSunflower.Extras')
    lines.append('')
    lines.append('/-- The extra sets, in chunks. -/')
    lines.append('def extraChunks : List (List (Nat × Nat × Nat)) := [')
    lines.append(',\n'.join('  ' + fmt(ch) for ch in chunks) + ']')
    lines.append('')
    names = ['00', '01', '10', '11']
    for nm, val in zip(names, extra_counts):
        lines.append(f'/-- Number of extra sets with port bits `{nm}`. -/')
        lines.append(f'def extraN{nm} : Nat := {val}')
        lines.append('')
    for nm, val in zip(names, n):
        lines.append(f'/-- Number of sets of the block with port bits `{nm}`. -/')
        lines.append(f'def blockN{nm} : Nat := {val}')
        lines.append('')
    lines.append('/-- Number of sets of the block. -/')
    lines.append(f'def blockCard : Nat := {sum(n)}')
    lines.append('')
    lines.append('end C49aSunflower.Extras')
    lines.append('')
    with open(os.path.join(root, 'C49a', 'Extras.lean'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines))

    values = {'N00': n[0], 'N01': n[1], 'N10': n[2], 'N11': n[3], 'RECORD': rec}
    for name, dest in (('Defs.lean', os.path.join('C49a', 'Defs.lean')),
                       ('Asymptotics.lean', os.path.join('C49a', 'Asymptotics.lean')),
                       ('Challenge.lean', 'Challenge.lean')):
        text = render(os.path.join(here, 'templates', name + '.in'), values)
        with open(os.path.join(root, dest), 'w', encoding='utf-8') as f:
            f.write(text)

    a, b, c, d = n[1], n[0], n[3], n[2]
    rho = (a + d + math.sqrt((a - d) ** 2 + 4 * b * c)) / 2
    print(f'extras: {len(extras)} sets, port counts {extra_counts}')
    print(f'pure gluing part: {sum(main_counts)} sets, port counts {main_counts}')
    print(f'block: {sum(n)} sets, port counts (N00, N01, N10, N11) = {tuple(n)}')
    print(f'transfer matrix [[{a}, {b}], [{c}, {d}]], Perron root about {rho:.6f}')
    print(f'recordBound = {rec} / 10^15, rate about {rho ** (1 / 24):.15f}')
    print('wrote C49a/Extras.lean, C49a/Defs.lean, C49a/Asymptotics.lean, Challenge.lean')


if __name__ == '__main__':
    main()
