// Single-word extension scan for the four-state model.
// For each label a and EVERY 24-bit word x not in L_a, decide whether L_a + {x} keeps the local
// step condition with the same invariant R (34 reachable ordered triples), i.e.
//  (i)  for every ordered (b,c) with (src a, src b, src c) in R whose destination triple is not in
//       R or is constant: no (y,z) in L_b x L_c with (x,y,z) compatible  [H_bc(x) = 0]
//  (ii) for every c with (src a, src a, src c) in R whose destination (dst a, dst a, dst c) is not
//       in R or is constant: no z in L_c with z a superset of x (z = x included)  [S_c(x) = 0]
// (R and the counts are symmetric under permutations, so x in the first slot suffices.)
// H is computed for all x at once with the transposed rank-2 transform, modulo a prime p > 2^60;
// the sum over (b,c) of the true counts is < 2^60, so "sum == 0 mod p" iff all are zero.
// Output: per label, the list of admissible words. These are CANDIDATES only (pairs of new words
// can still conflict); anything selected must be re-verified by the full checkers.
// Usage: cand PRIME l0..l11 > candidates.txt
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
static const int SRC[12]={0,1,0,1,2,0,2,2,3,3,3,2}, DST[12]={1,1,0,0,0,2,2,3,0,2,3,1};
static const char *RS[12]={"000","001","003","012","022","023","111","122","133","222","223","333"};
static int inR(int a,int b,int c){int t[3]={a,b,c};for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(t[j]<t[i]){int x=t[i];t[i]=t[j];t[j]=x;}
  for(int i=0;i<12;i++) if(RS[i][0]-'0'==t[0]&&RS[i][1]-'0'==t[1]&&RS[i][2]-'0'==t[2]) return 1; return 0;}
int main(int argc,char**argv){
  if(argc!=14){fprintf(stderr,"usage\n");return 2;}
  P=strtoull(argv[1],0,10);
  u64 s5=powm(5,(P+1)/4); if(mulm(s5,s5)!=5){fprintf(stderr,"bad prime\n");return 2;}
  u64 inv2=invm(2), r1=mulm(subm(s5,1),inv2), r2=mulm(subm(P-s5,1),inv2), d=invm(subm(r1,r2));
  u64 l1=mulm(subm(1,r2),d), l2=mulm(subm(r1,1),d);
  for(int w=0;w<=3;w++){u64 v=addm(mulm(l1,powm(r1,w)),mulm(l2,powm(r2,w)));if(v!=(w==2?0u:1u)){fprintf(stderr,"decomp\n");return 3;}}
  u64 *F[12]; unsigned char *mem[12]; long len[12];
  for(int t=0;t<12;t++){
    F[t]=calloc(SZ,8); mem[t]=calloc(SZ,1);
    FILE*f=fopen(argv[2+t],"r"); unsigned long long x; long n=0;
    while(fscanf(f,"%llu",&x)==1){ if(x>=SZ){fprintf(stderr,"range\n");return 2;} F[t][x]=1; mem[t][x]=1; n++; }
    fclose(f); len[t]=n;
    for(int b=0;b<NB;b++){ u64 h=1u<<b;
      #pragma omp parallel for schedule(static)
      for(long j=0;j<SZ;j++) if(!(j&h)){ u64 f0=F[t][j], f1=F[t][j|h]; F[t][j]=addm(f0,mulm(r1,f1)); F[t][j|h]=addm(f0,mulm(r2,f1)); } }
  }
  // superset counts per list (exact, u32)
  uint32_t *Sup[12];
  for(int t=0;t<12;t++){ Sup[t]=calloc(SZ,4); for(long j=0;j<SZ;j++) Sup[t][j]=mem[t][j];
    for(int b=0;b<NB;b++){ u64 h=1u<<b;
      #pragma omp parallel for schedule(static)
      for(long j=0;j<SZ;j++) if(!(j&h)) Sup[t][j]+=Sup[t][j|h]; } }
  u64 *L=malloc(SZ*8); L[0]=powm(l1,NB); u64 ratio=mulm(l2,invm(l1));
  for(long j=1;j<SZ;j++){ long lo=j&(-j); L[j]=mulm(L[j^lo],ratio); }
  u64 *G=malloc(SZ*8); uint32_t *SS=malloc(SZ*4);
  for(int a=0;a<12;a++){
    int npairs=0;
    #pragma omp parallel for schedule(static)
    for(long j=0;j<SZ;j++) G[j]=0;
    for(int b=0;b<12;b++)for(int c=0;c<12;c++){
      if(!inR(SRC[a],SRC[b],SRC[c])) continue;
      int da=DST[a],db=DST[b],dc=DST[c];
      int bad=!inR(da,db,dc) || (da==db&&db==dc);
      if(!bad) continue; npairs++;
      #pragma omp parallel for schedule(static)
      for(long j=0;j<SZ;j++) G[j]=addm(G[j],mulm(L[j],mulm(F[b][j],F[c][j])));
    }
    // transposed transform: (g0,g1) -> (g0+g1, r1 g0 + r2 g1)
    for(int b=0;b<NB;b++){ u64 h=1u<<b;
      #pragma omp parallel for schedule(static)
      for(long j=0;j<SZ;j++) if(!(j&h)){ u64 g0=G[j], g1=G[j|h]; G[j]=addm(g0,g1); G[j|h]=addm(mulm(r1,g0),mulm(r2,g1)); } }
    // superset condition
    memset(SS,0,(size_t)SZ*4); int nsup=0;
    for(int c=0;c<12;c++){
      if(!inR(SRC[a],SRC[a],SRC[c])) continue;
      int da=DST[a],dc=DST[c];
      int bad=!inR(da,da,dc) || (da==dc);
      if(!bad) continue; nsup++;
      for(long j=0;j<SZ;j++) SS[j]+=Sup[c][j];
    }
    long nc=0;
    for(long x=0;x<SZ;x++){ if(mem[a][x]) continue; if(G[x]==0 && SS[x]==0){ printf("%d %ld\n",a,x); nc++; } }
    // sanity: every existing word x of L_a must have G[x] == 0 once its own diagonal is removed;
    // we only report the count of existing words with G == 0 as a diagnostic.
    long ok_exist=0; for(long x=0;x<SZ;x++) if(mem[a][x] && G[x]==0) ok_exist++;
    fprintf(stderr,"label %d (%d->%d): bad pairs %d, bad supersets %d, candidates %ld, existing words with H==0: %ld of %ld\n",
            a,SRC[a],DST[a],npairs,nsup,nc,ok_exist,len[a]);
    fflush(stdout);
  }
  return 0;
}
