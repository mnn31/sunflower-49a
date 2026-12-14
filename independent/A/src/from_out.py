"""analyze a saved sfcheck output: from_out.py OUTFILE KMAX"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import analyze
r = {}
for line in open(sys.argv[1]):
    t = line.split()
    if not t: continue
    if t[0] == 'lines': r.update(lines=int(t[1]), distinct=int(t[3]), max=int(t[5]), range_ok=int(t[7]), nonnumeric=int(t[9]))
    elif t[0] == 'N00': r['N'] = [[int(t[1]), int(t[3])], [int(t[5]), int(t[7])]]
    elif t[0] == 'P': r['P'] = int(t[1])
    elif t[0] == 'T':
        v = list(map(int, t[1:])); r['T'] = [v[8*a:8*a+8] for a in range(8)]
v = analyze.verdict(r, int(sys.argv[2]))
for k, val in v.items():
    if k == 'chains':
        for c in val: print('chain k=%d members=%d ie_triples=%d equal=%s' % c)
    else: print(k, val)
print('max < 2^26:', r['max'] < 2**26)
