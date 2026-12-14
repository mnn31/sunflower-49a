#!/usr/bin/env python3
"""Exact arithmetic certificate for a block (standard library only).
Input: file of bitmasks (one per line), nbits, port bits L R, period (= nbits - 2).
Checks distinctness/range, computes exact port counts N_ij (i = L bit, j = R bit), the transfer matrix
M = [[N01,N00],[N11,N10]] (x_new = M x counts chains by the bit of the free right port), and
  rho = ((N01+N10) + sqrt((N01-N10)^2 + 4 N00 N11)) / 2.
Then proves by integer arithmetic only:
 (1) q_dec < rho^(1/period) for the largest 15-decimal q_dec (and prints a 30-digit floor),
 (2) the finite certificate: with S = 10^80, A_0 = floor(S*M/q^period) entrywise, A_{r+1} = floor(A_r^2 / S) entrywise,
     after R squarings  100 * (1^T A_R 1) > 101 * S * q^2, hence a chain of k = 2^R blocks has more than (101/100) q^(period*k+2)
     sets on period*k+2 points.
This script does NOT check the sunflower property; chk1.c and chk2.rs do."""
import sys, json, hashlib
from math import isqrt
def main():
    path=sys.argv[1]; nbits=int(sys.argv[2]); L=int(sys.argv[3]); R=int(sys.argv[4]); period=nbits-2
    data=open(path,'rb').read(); masks=[int(x) for x in data.split()]
    assert len(set(masks))==len(masks), "duplicate masks"
    assert all(0<=m<(1<<nbits) for m in masks), "mask out of range"
    N=[[0,0],[0,0]]
    for m in masks: N[(m>>L)&1][(m>>R)&1]+=1
    a,b,c,d=N[0][0],N[0][1],N[1][0],N[1][1]
    disc=(b-c)**2+4*a*d      # 2*rho = (b+c) + sqrt(disc)
    def below(p,den):        # is (p/den)^period < rho ?   <=> 2 p^P - (b+c) den^P < sqrt(disc) den^P
        lhs=2*p**period-(b+c)*den**period
        return lhs<=0 or lhs*lhs<disc*den**(2*period)
    def floor_digits(k):
        den=10**k; lo,hi=den,2*den   # 1 < rate < 2
        assert below(lo,den) and not below(hi,den)
        while hi-lo>1:
            mid=(lo+hi)//2
            if below(mid,den): lo=mid
            else: hi=mid
        return lo
    p15=floor_digits(15); p30=floor_digits(30)
    # p15 is the largest integer with (p15/1e15)^period < rho; strictness: rho irrational unless disc is a square
    sq=isqrt(disc); irrational=(sq*sq!=disc)
    q_p,q_d=p15,10**15
    S=10**80
    M=[[b,a],[d,c]]
    A=[[M[i][j]*S*q_d**period//q_p**period for j in range(2)] for i in range(2)]
    Rfound=None
    for r in range(0,200):
        tot=A[0][0]+A[0][1]+A[1][0]+A[1][1]
        if 100*tot*q_d**2>101*S*q_p**2: Rfound=r; break
        A=[[(A[i][0]*A[0][j]+A[i][1]*A[1][j])//S for j in range(2)] for i in range(2)]
    out=dict(file=path.split('/')[-1],sha256=hashlib.sha256(data).hexdigest(),sets=len(masks),nbits=nbits,port_L=L,port_R=R,period=period,
             N00=a,N01=b,N10=c,N11=d,transfer_matrix=M,
             rho_exact=f"(({b}+{c}) + sqrt(({b}-{c})^2 + 4*{a}*{d}))/2" , radicand=disc, rho_irrational=irrational,
             rate_floor_15=f"{p15//10**15}.{p15%10**15:015d}", rate_floor_30=f"{p30//10**30}.{p30%10**30:030d}",
             finite_certificate=dict(q=f"{p15//10**15}.{p15%10**15:015d}",scale="10^80",squarings=Rfound,blocks=f"2^{Rfound}",points=period*2**Rfound+2 if Rfound is not None else None,
                                     statement="100*(sum of entries of A_R) > 101*S*q^2, so the chain has more than (101/100)*q^points sets"))
    if b==c: out['rho_exact_symmetric']=f"{b} + sqrt({a*d})"
    print(json.dumps(out,indent=1))
    assert Rfound is not None
if __name__=="__main__": main()
