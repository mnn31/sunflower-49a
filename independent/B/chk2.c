/* Second, structurally different checker for property P (no hashing, no index restriction):
   for each A, counting-sort ALL other members by trace X&A (two 13-bit passes),
   then inside each run of equal trace test all pairs for disjointness outside A.
   Distinctness by full sort; antichain by direct subset test over all ordered pairs. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int cmpu(const void*a,const void*b){uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); size_t n=0,cap=1<<20; uint32_t*F=malloc(cap*4); unsigned long v;
  while(fscanf(f,"%lu",&v)==1){ if(n==cap){cap*=2;F=realloc(F,cap*4);} if(v>>26){printf("OUT OF RANGE\n");return 1;} F[n++]=v; }
  uint32_t*S=malloc(n*4); memcpy(S,F,n*4); qsort(S,n,4,cmpu);
  for(size_t i=1;i<n;i++) if(S[i]==S[i-1]){printf("DUPLICATE\n");return 1;}
  uint32_t*t1=malloc(n*4),*t2=malloc(n*4),*o1=malloc(n*4),*o2=malloc(n*4); size_t cnt[8193];
  unsigned long long tests=0;
  for(size_t i=0;i<n;i++){
    uint32_t A=F[i]; size_t m=0;
    for(size_t j=0;j<n;j++){ if(j==i)continue; uint32_t X=F[j];
      if((X&A)==X||(X&A)==A){printf("CONTAINMENT %u %u\n",X,A);return 1;}
      t1[m]=X&A; o1[m]=X&~A; m++; }
    for(int pass=0;pass<2;pass++){
      int sh=pass*13; memset(cnt,0,sizeof cnt);
      uint32_t*ti=pass?t2:t1,*oi=pass?o2:o1,*to=pass?t1:t2,*oo=pass?o1:o2;
      for(size_t j=0;j<m;j++) cnt[((ti[j]>>sh)&8191)+1]++;
      for(int b=0;b<8192;b++) cnt[b+1]+=cnt[b];
      for(size_t j=0;j<m;j++){ size_t p=cnt[(ti[j]>>sh)&8191]++; to[p]=ti[j]; oo[p]=oi[j]; }
    }
    for(size_t s=0;s<m;){ size_t e=s; while(e<m&&t1[e]==t1[s])e++;
      for(size_t x=s;x<e;x++) for(size_t y=x+1;y<e;y++){ tests++; if((o1[x]&o1[y])==0){printf("SUNFLOWER A=%u trace=%u\n",A,t1[x]);return 1;} }
      s=e; }
    if(argc>2&&i%10000==0){fprintf(stderr,"i=%zu tests=%llu\n",i,tests);}
  }
  printf("OK n=%zu P holds; pair tests=%llu\n",n,tests); return 0;
}
