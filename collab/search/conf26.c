// Conflict enumerator for the k-state model. Patterns file: one line per list l,
//   "l | b,c b,c ... | d d ..."  (forbidden list pairs for (x,y,z) and superset lists for (x,x,z),
// as computed by scan26.py). Candidates on stdin: "l x" per line. For each candidate prints
//   "l x | b:y,c:z | ... | S d:z | ..."
// listing every existing word that takes part in a forbidden triple with x in the first slot.
// Usage: conf26 PATTERNS list0 ... listN-1 < candidates > conflicts
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
#define MAXL 64
static int cmp(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static u64 *Lv[MAXL]; static long Ln[MAXL];
static int np[MAXL], pb[MAXL][4096], pc[MAXL][4096], ns[MAXL], sd[MAXL][MAXL];
static long splitp(const u64*v,long lo,long hi,int bit){u64 m=1ULL<<bit;long l=lo,h=hi;while(l<h){long md=l+(h-l)/2;if(v[md]&m)h=md;else l=md+1;}return l;}
static u64 X; static const u64 *B,*C; static int lb,lc;
static void walk(long b0,long b1,long c0,long c1,int bit){
  if(b0>=b1||c0>=c1) return;
  if(bit<0){ for(long i=b0;i<b1;i++)for(long j=c0;j<c1;j++) printf(" | %d:%llu,%d:%llu",lb,(unsigned long long)B[i],lc,(unsigned long long)C[j]); return; }
  long bm=splitp(B,b0,b1,bit), cm=splitp(C,c0,c1,bit);
  if((X>>bit)&1){ walk(b0,bm,c0,cm,bit-1); walk(bm,b1,cm,c1,bit-1); }                       // 100, 111
  else { walk(b0,bm,c0,cm,bit-1); walk(bm,b1,c0,cm,bit-1); walk(b0,bm,cm,c1,bit-1); }       // 000, 010, 001
}
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage\n");return 2;}
  int NL=argc-2; if(NL>MAXL){fprintf(stderr,"too many lists\n");return 2;}
  FILE*pf=fopen(argv[1],"r"); if(!pf){perror(argv[1]);return 2;}
  static char buf[1<<20];
  while(fgets(buf,sizeof buf,pf)){
    char*s1=strchr(buf,'|'); if(!s1) continue; char*s2=strchr(s1+1,'|'); int l=atoi(buf);
    if(l<0||l>=NL){fprintf(stderr,"bad list in patterns\n");return 2;}
    char*e=s1+1; int b,c,n;
    while(e<(s2?s2:buf+strlen(buf)) && sscanf(e," %d,%d%n",&b,&c,&n)==2){ pb[l][np[l]]=b; pc[l][np[l]]=c; np[l]++; e+=n; }
    if(s2){ e=s2+1; int d; while(sscanf(e," %d%n",&d,&n)==1){ sd[l][ns[l]++]=d; e+=n; } }
  }
  fclose(pf);
  for(int t=0;t<NL;t++){ long cap=1024; Lv[t]=malloc(cap*8); Ln[t]=0; FILE*f=fopen(argv[2+t],"r"); if(!f){perror(argv[2+t]);return 2;} unsigned long long x;
    while(fscanf(f,"%llu",&x)==1){ if(Ln[t]==cap){cap*=2;Lv[t]=realloc(Lv[t],cap*8);} Lv[t][Ln[t]++]=x; } fclose(f); qsort(Lv[t],Ln[t],8,cmp); }
  char line[256];
  while(fgets(line,sizeof line,stdin)){
    int a; unsigned long long x; if(sscanf(line,"%d %llu",&a,&x)!=2) continue; X=x;
    printf("%d %llu",a,x);
    for(int i=0;i<np[a];i++){ lb=pb[a][i]; lc=pc[a][i]; B=Lv[lb]; C=Lv[lc]; walk(0,Ln[lb],0,Ln[lc],23); }
    for(int i=0;i<ns[a];i++){ int d=sd[a][i]; for(long j=0;j<Ln[d];j++) if((Lv[d][j]&x)==x) printf(" | S %d:%llu",d,(unsigned long long)Lv[d][j]); }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
