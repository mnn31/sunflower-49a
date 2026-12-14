#!/usr/bin/env python3
"""Rebuild the block from its description (standard library only) and compare with block_masks.txt.
Points: bits 0..5 core (bit 0 = left port, bit 1 = right port), bits 6..15 first pendant, bits 16..25 second pendant.
1. H = the 121-set family on Z_11 of [Cla2026]: images of {0,1,2,3,4,5,6}, {0,1,2,3,4,6,7}, {0,1,2,6,9} under x -> a x + b, a a nonzero square.
   Root = point 0.  P_0 = {h minus root : h in H, root in h} (75 sets), P_1 = {h : root not in h} (46 sets), both as 10-bit masks (h >> 1).
2. X = Du's 27 masks on 8 points (bit 0, bit 1 = pendant attachment points, bits 2..7 = core).  For x in X with attachment bits (i,j) and
   core c = x >> 2 take all (c,u,v), u in P_i, v in P_j.  This is two applications of [DEGKM1997] Lemma 4.4: 104,866 sets.
3. Adjoin the sets listed in extras_masks.txt (found by search; their correctness is established only by the exhaustive checkers).
Usage: build_block.py extras_masks.txt block_masks.txt"""
import sys
X=[3,30,46,53,57,77,85,90,102,105,114,124,141,150,153,165,170,178,188,198,202,209,220,225,236,244,248]
def z11():
    sq=sorted({a*a%11 for a in range(1,11)}); out=set()
    for base in ([0,1,2,3,4,5,6],[0,1,2,3,4,6,7],[0,1,2,6,9]):
        for a in sq:
            for b in range(11): out.add(sum(1<<((a*x+b)%11) for x in base))
    return sorted(out)
H=z11(); assert len(H)==121
P=[[h>>1 for h in H if (h&1)==1-b] for b in (0,1)]; assert (len(P[0]),len(P[1]))==(75,46)
fam=[(x>>2)|(u<<6)|(v<<16) for x in X for u in P[x&1] for v in P[(x>>1)&1]]
assert len(set(fam))==104866
ex=[int(l.split()[0]) for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
fam=sorted(fam+ex); assert len(set(fam))==len(fam)
ref=[int(x) for x in open(sys.argv[2]).read().split()]
N=[0]*4
for m in fam: N[2*(m&1)+((m>>1)&1)]+=1
print("rebuilt",len(fam),"sets; gluing part 104866; extras",len(ex),"; identical to block file:",fam==ref)
print("port counts N00,N01,N10,N11 =",N)
sys.exit(0 if fam==ref else 1)
