// Checker A (spectral). Counts, for every ordered triple of edge labels (a,b,c), the number of
// ordered word triples (x,y,z) in L_a x L_b x L_c with x&y == x&z == y&z, i.e. no coordinate
// holds exactly two ones. Words are 24-bit masks.
//
// Method: the 2x2x2 indicator tensor T(a,b,c) = [a+b+c != 2] has rank 2:
//   T(a,b,c) = l1*r1^(a+b+c) + l2*r2^(a+b+c),  r1,r2 the roots of u^2+u-1, l1+l2 = 1, l1 r1 + l2 r2 = 1.
// Hence count = sum_{k in {1,2}^24} prod_i l_{k_i} * Fa(k) Fb(k) Fc(k), with the per-coordinate
// transform F(k) = sum_x f(x) prod_i r_{k_i}^{x_i}. Everything is done modulo a prime p ~ 2^61 with
// p = 3 mod 4 and 5 a square mod p. True counts are < 36688^3 < 2^46 < p, so the residue is the count.
// Run with two different primes; both must agree.
//
// Usage: spec PRIME list0 list1 ... listN-1   (prints "a b c count" for all N^3 ordered triples)
// Lists must have at most 2^20 words each, so that every count is < 2^60 < p.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif
typedef uint64_t u64; typedef unsigned __int128 u128;
#define NB 24
#define SZ (1u<<NB)
static u64 P;
static inline u64 mulm(u64 a,u64 b){return (u64)((u128)a*b%P);}
static inline u64 addm(u64 a,u64 b){u64 s=a+b; return s>=P?s-P:s;}
static inline u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
static u64 powm(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
static u64 invm(u64 a){return powm(a,P-2);}
static int isprime(u64 n){ // deterministic Miller-Rabin for 64-bit
  if(n<2)return 0; u64 sm[]={2,3,5,7,11,13,17,19,23,29,31,37}; for(int i=0;i<12;i++){if(n%sm[i]==0)return n==sm[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  u64 saveP=P;P=n;int ok=1;
  for(int i=0;i<12&&ok;i++){u64 x=powm(sm[i],d);if(x==1||x==n-1)continue;int c=0;for(int r=1;r<s;r++){x=mulm(x,x);if(x==n-1){c=1;break;}}if(!c)ok=0;}
  P=saveP;return ok;}
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: spec PRIME l0 .. lN-1\n");return 2;}
  int NL=argc-2;
  P=strtoull(argv[1],0,10);
  if(!isprime(P)||P%4!=3||!(P%5==1||P%5==4)||P<(1ULL<<60)){fprintf(stderr,"bad prime\n");return 2;}
  u64 s5=powm(5,(P+1)/4); if(mulm(s5,s5)!=5){fprintf(stderr,"no sqrt5\n");return 2;}
  u64 inv2=invm(2);
  u64 r1=mulm(subm(s5,1),inv2), r2=mulm(subm(P-s5,1),inv2); // (-1+s5)/2, (-1-s5)/2
  u64 d=invm(subm(r1,r2));
  u64 l1=mulm(subm(1,r2),d), l2=mulm(subm(r1,1),d);
  // self-test of the decomposition on all 8 patterns
  for(int w=0;w<=3;w++){u64 v=addm(mulm(l1,powm(r1,w)),mulm(l2,powm(r2,w))); u64 want=(w==2)?0:1;
    if(v!=want){fprintf(stderr,"decomposition test failed at weight %d\n",w);return 3;}}
  u64 **F=malloc(NL*sizeof(u64*)); long *len=malloc(NL*sizeof(long));
  for(int t=0;t<NL;t++){
    F[t]=calloc(SZ,sizeof(u64)); if(!F[t]){fprintf(stderr,"oom\n");return 2;}
    FILE*f=fopen(argv[2+t],"r"); if(!f){fprintf(stderr,"open %s\n",argv[2+t]);return 2;}
    unsigned long long x; long n=0;
    while(fscanf(f,"%llu",&x)==1){ if(x>=SZ){fprintf(stderr,"word out of range in %s\n",argv[2+t]);return 2;}
      if(F[t][x]){fprintf(stderr,"duplicate word %llu in %s\n",x,argv[2+t]);return 2;} F[t][x]=1; n++; }
    fclose(f); len[t]=n; if(n>(1L<<20)){fprintf(stderr,"list too long\n");return 2;}
    // transform
    for(int b=0;b<NB;b++){ u64 h=1u<<b;
      #pragma omp parallel for schedule(static)
      for(long j=0;j<SZ;j++) if(!(j&h)){ u64 f0=F[t][j], f1=F[t][j|h];
        F[t][j]=addm(f0,mulm(r1,f1)); F[t][j|h]=addm(f0,mulm(r2,f1)); } }
    fprintf(stderr,"list %d: %ld words transformed\n",t,n);
  }
  // Lambda(k) = l1^(#zeros) l2^(#ones) ; bit set = root r2
  u64 *L=malloc(SZ*sizeof(u64)); L[0]=powm(l1,NB);
  u64 ratio=mulm(l2,invm(l1));
  for(long j=1;j<SZ;j++){ long lo=j&(-j); L[j]=mulm(L[j^lo],ratio); }
  u64 *C=calloc((size_t)NL*NL*NL,sizeof(u64)); u64 *AB=malloc(SZ*sizeof(u64));
  for(int a=0;a<NL;a++)for(int b=a;b<NL;b++){
    #pragma omp parallel for schedule(static)
    for(long j=0;j<SZ;j++) AB[j]=mulm(mulm(L[j],F[a][j]),F[b][j]);
    for(int c=b;c<NL;c++){
    u64 part[256]={0}; int nth=1;
    #pragma omp parallel
    { int id=0;
      #ifdef _OPENMP
      id=omp_get_thread_num();
      #pragma omp single
      nth=omp_get_num_threads();
      #endif
      u64 loc=0;
      #pragma omp for schedule(static)
      for(long j=0;j<SZ;j++){ loc=addm(loc,mulm(AB[j],F[c][j])); }
      part[id]=loc; }
    if(nth>256){fprintf(stderr,"too many threads\n");exit(2);}
    u64 s=0; for(int i=0;i<nth;i++) s=addm(s,part[i]);
    int ix[3]={a,b,c};
    for(int p0=0;p0<3;p0++)for(int p1=0;p1<3;p1++)for(int p2=0;p2<3;p2++)
      if(p0!=p1&&p1!=p2&&p0!=p2) C[((size_t)ix[p0]*NL+ix[p1])*NL+ix[p2]]=s;
  }}
  for(int a=0;a<NL;a++)for(int b=0;b<NL;b++)for(int c=0;c<NL;c++) printf("%d %d %d %llu\n",a,b,c,(unsigned long long)C[((size_t)a*NL+b)*NL+c]);
  for(int t=0;t<NL;t++) fprintf(stderr,"len %d %ld\n",t,len[t]);
  return 0;
}
