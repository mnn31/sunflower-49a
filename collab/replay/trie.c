// Checker B (trie descent). For every ordered triple of label lists (a,b,c) count ordered word
// triples (x,y,z) with x&y == x&z == y&z. Descends the three sorted lists bit by bit from the top
// (bit NB-1 down to 0); at each bit only the patterns 000,100,010,001,111 are followed.
// Counts are exact 64-bit integers (no caching, no modular arithmetic).
// Usage: trie NB list0 ... listK-1   -> "a b c count" for all K^3 ordered triples.
// With NB and exactly three lists and the flag -brute as first arg, does an O(|A||B||C|) brute force.
// Env TRIE_SLICE=i/m: only the triples with a % m == i (to run m processes in parallel).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int cmp(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
typedef struct{u64*v;long n;}List;
static long splitp(const u64*v,long lo,long hi,int bit){u64 m=1ULL<<bit;long l=lo,h=hi;while(l<h){long md=l+(h-l)/2;if(v[md]&m)h=md;else l=md+1;}return l;}
static const u64 *A,*B,*C;
static u64 walk(long a0,long a1,long b0,long b1,long c0,long c1,int bit){
  if(a0>=a1||b0>=b1||c0>=c1) return 0;
  if(bit<0) return (u64)(a1-a0)*(u64)(b1-b0)*(u64)(c1-c0); // ranges of equal words (distinct lists => size 1 each)
  long am=splitp(A,a0,a1,bit),bm=splitp(B,b0,b1,bit),cm=splitp(C,c0,c1,bit);
  return walk(a0,am,b0,bm,c0,cm,bit-1)   // 000
       + walk(am,a1,b0,bm,c0,cm,bit-1)   // 100
       + walk(a0,am,bm,b1,c0,cm,bit-1)   // 010
       + walk(a0,am,b0,bm,cm,c1,bit-1)   // 001
       + walk(am,a1,bm,b1,cm,c1,bit-1);  // 111
}
static List rd(const char*p,int nb){List L;long cap=1024;L.v=malloc(cap*8);L.n=0;FILE*f=fopen(p,"r");if(!f){perror(p);exit(2);}
  unsigned long long x;while(fscanf(f,"%llu",&x)==1){if(nb<64&&(x>>nb)){fprintf(stderr,"range %s\n",p);exit(2);}if(L.n==cap){cap*=2;L.v=realloc(L.v,cap*8);}L.v[L.n++]=x;}
  fclose(f);qsort(L.v,L.n,8,cmp);for(long i=1;i<L.n;i++)if(L.v[i]==L.v[i-1]){fprintf(stderr,"dup %s\n",p);exit(2);}return L;}
int main(int argc,char**argv){
  if(argc>=2&&!strcmp(argv[1],"-brute")){ // brute force on three lists
    int nb=atoi(argv[2]);List X=rd(argv[3],nb),Y=rd(argv[4],nb),Z=rd(argv[5],nb);u64 cnt=0;
    for(long i=0;i<X.n;i++)for(long j=0;j<Y.n;j++){u64 xy=X.v[i]&Y.v[j];
      for(long k=0;k<Z.n;k++){ if((X.v[i]&Z.v[k])==xy&&(Y.v[j]&Z.v[k])==xy) cnt++; }}
    printf("%llu\n",(unsigned long long)cnt);return 0;}
  int nb=atoi(argv[1]);int K=argc-2;List*L=malloc(K*sizeof(List));
  for(int t=0;t<K;t++)L[t]=rd(argv[2+t],nb);
  int si=0,sm=1; if(getenv("TRIE_SLICE")){ if(sscanf(getenv("TRIE_SLICE"),"%d/%d",&si,&sm)!=2||sm<1||si<0||si>=sm){fprintf(stderr,"bad TRIE_SLICE\n");return 2;} }
  for(int a=0;a<K;a++)if(a%sm==si)for(int b=0;b<K;b++)for(int c=0;c<K;c++){
    A=L[a].v;B=L[b].v;C=L[c].v;
    u64 r=walk(0,L[a].n,0,L[b].n,0,L[c].n,nb-1);
    printf("%d %d %d %llu\n",a,b,c,(unsigned long long)r);fflush(stdout);}
  return 0;
}
