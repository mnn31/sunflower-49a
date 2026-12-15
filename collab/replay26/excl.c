// For every 24-bit word x: G(x) = sum over the given list pairs (b,c) of #{(y,z) in Lb x Lc :
// (x,y,z) compatible}, and S(x) = sum over the given lists d of #{f in Ld : f contains x}.
// Prints the words x with G(x) == 0 and S(x) == 0 (the words not excluded by one-word violations).
// G uses the transpose of the rank-2 transform of ../replay/spec.c, modulo a 61-bit prime; true
// values are < 2^60 < p, so G(x) == 0 mod p iff G(x) == 0. S uses a superset-sum (zeta) transform.
// Usage: excl PRIME "b,c b,c ..." "d d ..." list0 ... listN-1
// Env EXCL_T=T (T > 0): print instead "x G S" for the words with 0 < G(x) + S(x) <= T
// (words that a few conflicts block; for exchange search).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define NB 24
#define SZ (1u<<NB)
static u64 P;
static inline u64 mulm(u64 a,u64 b){return (u64)((u128)a*b%P);}
static inline u64 addm(u64 a,u64 b){u64 s=a+b; return s>=P?s-P:s;}
static inline u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
static u64 powm(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
static u64 invm(u64 a){return powm(a,P-2);}
static u64 r1,r2;
static void fwd(u64*F){ for(int b=0;b<NB;b++){u64 h=1u<<b;
  #pragma omp parallel for
  for(long j=0;j<SZ;j++) if(!(j&h)){u64 f0=F[j],f1=F[j|h];F[j]=addm(f0,mulm(r1,f1));F[j|h]=addm(f0,mulm(r2,f1));}}}
static void bwdT(u64*F){ for(int b=0;b<NB;b++){u64 h=1u<<b;   // transpose: (h1,h2) -> (h1+h2, r1 h1 + r2 h2)
  #pragma omp parallel for
  for(long j=0;j<SZ;j++) if(!(j&h)){u64 a=F[j],c=F[j|h];F[j]=addm(a,c);F[j|h]=addm(mulm(r1,a),mulm(r2,c));}}}
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage\n");return 2;}
  P=strtoull(argv[1],0,10); if(P%4!=3||P<(1ULL<<60)){fprintf(stderr,"bad prime\n");return 2;}
  u64 s5=powm(5,(P+1)/4); if(mulm(s5,s5)!=5){fprintf(stderr,"no sqrt5\n");return 2;}
  u64 inv2=invm(2); r1=mulm(subm(s5,1),inv2); r2=mulm(subm(P-s5,1),inv2);
  u64 d=invm(subm(r1,r2)); u64 l1=mulm(subm(1,r2),d), l2=mulm(subm(r1,1),d);
  for(int w=0;w<=3;w++){u64 v=addm(mulm(l1,powm(r1,w)),mulm(l2,powm(r2,w))); if(v!=(w==2?0u:1u)){fprintf(stderr,"decomp\n");return 3;}}
  int NL=argc-4; char **files=argv+4;
  u64 **F=calloc(NL,sizeof(u64*)); unsigned char *need=calloc(NL,1);
  int pb[1000],pc[1000],np=0; { char*s=strdup(argv[2]); for(char*t=strtok(s," ");t;t=strtok(0," ")){ if(sscanf(t,"%d,%d",&pb[np],&pc[np])!=2){fprintf(stderr,"pairs\n");return 2;} need[pb[np]]=need[pc[np]]=1; np++; } }
  int sd[100],ns=0; { char*s=strdup(argv[3]); for(char*t=strtok(s," ");t;t=strtok(0," ")) sd[ns++]=atoi(t); }
  unsigned char **mem=calloc(NL,sizeof(void*));
  for(int t=0;t<NL;t++){ mem[t]=calloc(SZ,1); FILE*f=fopen(files[t],"r"); if(!f){perror(files[t]);return 2;}
    unsigned long long x; while(fscanf(f,"%llu",&x)==1){ if(x>=SZ||mem[t][x]){fprintf(stderr,"bad word\n");return 2;} mem[t][x]=1; } fclose(f);
    if(need[t]){ F[t]=calloc(SZ,8); for(long j=0;j<SZ;j++) F[t][j]=mem[t][j]; fwd(F[t]); } }
  u64 *L=malloc(SZ*8); L[0]=powm(l1,NB); u64 ratio=mulm(l2,invm(l1));
  for(long j=1;j<SZ;j++){ long lo=j&(-j); L[j]=mulm(L[j^lo],ratio); }
  u64 *H=calloc(SZ,8);
  for(int i=0;i<np;i++){ u64*A=F[pb[i]],*B=F[pc[i]];
    #pragma omp parallel for
    for(long j=0;j<SZ;j++) H[j]=addm(H[j],mulm(L[j],mulm(A[j],B[j]))); }
  bwdT(H);
  uint32_t *Sx=calloc(SZ,4);
  for(int i=0;i<ns;i++) for(long j=0;j<SZ;j++) Sx[j]+=mem[sd[i]][j];
  for(int b=0;b<NB;b++){ u64 h=1u<<b; for(long j=0;j<SZ;j++) if(!(j&h)) Sx[j]+=Sx[j|h]; }
  long T=getenv("EXCL_T")?atol(getenv("EXCL_T")):0;
  long nr=0;
  if(T>0){ for(long x=0;x<SZ;x++){ u64 tot=H[x]+Sx[x]; if(tot>0&&tot<=(u64)T&&H[x]<=(u64)T){ printf("%ld %llu %u\n",x,(unsigned long long)H[x],Sx[x]); nr++; } } }
  else for(long x=0;x<SZ;x++) if(H[x]==0&&Sx[x]==0){ printf("%ld\n",x); nr++; }
  fprintf(stderr,"remaining %ld\n",nr);
  return 0;
}
