// Checker 1 (C): exhaustive check that a family of bitmasks (<=64 bits) is
// "strongly 3-sunflower-free": A&B == A&C == B&C  implies A==B==C  (ordered triples, repetitions allowed).
// This implies Sperner (A subset B gives the triple (A,A,B)) and no 3-sunflower.
// Method: simultaneous descent over three sorted ranges, bit by bit from the top; at each bit only the
// five patterns 000,100,010,001,111 keep the three pairwise intersections equal.
// Counts ordered surviving triples; valid iff count == number of sets (the constant triples).
// Usage: chk1 file nbits [portL portR]   -> prints counts and port matrix.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 *S; static long n; static unsigned long long total=0, nonconst=0;
static u64 wa,wb,wc; static int have=0;
static int cmp(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
// range [lo,hi) all share bits above 'bit'; split point = first index with bit set
static long split(long lo,long hi,int bit){ u64 m=1ULL<<bit; long l=lo,h=hi; while(l<h){long mid=(l+h)/2; if(S[mid]&m) h=mid; else l=mid+1;} return l; }
static void walk(long a0,long a1,long b0,long b1,long c0,long c1,int bit){
  if(bit<0){ // single elements (distinct masks => ranges of size 1)
    for(long i=a0;i<a1;i++)for(long j=b0;j<b1;j++)for(long k=c0;k<c1;k++){
      total++; if(!(i==j&&j==k)){ nonconst++; if(!have){have=1;wa=S[i];wb=S[j];wc=S[k];} } }
    return; }
  long am=split(a0,a1,bit), bm=split(b0,b1,bit), cm=split(c0,c1,bit);
  int A0=am>a0,A1=a1>am,B0=bm>b0,B1=b1>bm,C0=cm>c0,C1=c1>cm;
  if(A0&&B0&&C0) walk(a0,am,b0,bm,c0,cm,bit-1);
  if(A1&&B0&&C0) walk(am,a1,b0,bm,c0,cm,bit-1);
  if(A0&&B1&&C0) walk(a0,am,bm,b1,c0,cm,bit-1);
  if(A0&&B0&&C1) walk(a0,am,b0,bm,cm,c1,bit-1);
  if(A1&&B1&&C1) walk(am,a1,bm,b1,cm,c1,bit-1);
}
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage\n");return 2;}
  FILE*f=fopen(argv[1],"r"); int nb=atoi(argv[2]); long cap=1<<20; S=malloc(cap*sizeof(u64)); unsigned long long x;
  while(fscanf(f,"%llu",&x)==1){ if(n==cap){cap*=2;S=realloc(S,cap*sizeof(u64));} S[n++]=x; }
  fclose(f);
  qsort(S,n,sizeof(u64),cmp);
  long dup=0; for(long i=1;i<n;i++) if(S[i]==S[i-1]) dup++;
  long oob=0; for(long i=0;i<n;i++) if(nb<64 && (S[i]>>nb)) oob++;
  printf("sets=%ld nbits=%d duplicates=%ld out_of_range=%ld\n",n,nb,dup,oob);
  if(dup||oob){printf("RESULT: FAIL (bad input)\n");return 1;}
  walk(0,n,0,n,0,n,nb-1);
  printf("ordered_equal_intersection_triples=%llu constant=%ld nonconstant=%llu\n",total,n,nonconst);
  if(argc>=5){int pl=atoi(argv[3]),pr=atoi(argv[4]); unsigned long long N[2][2]={{0,0},{0,0}};
    for(long i=0;i<n;i++) N[(S[i]>>pl)&1][(S[i]>>pr)&1]++;
    printf("ports L=%d R=%d: N00=%llu N01=%llu N10=%llu N11=%llu\n",pl,pr,N[0][0],N[0][1],N[1][0],N[1][1]);}
  if(nonconst){printf("witness: %llu %llu %llu\n",(unsigned long long)wa,(unsigned long long)wb,(unsigned long long)wc);printf("RESULT: FAIL\n");return 1;}
  printf("RESULT: PASS (strongly 3-sunflower-free, hence Sperner)\n");return 0;
}
