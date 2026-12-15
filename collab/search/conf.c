// Conflict enumerator. For each candidate (a, x) read from stdin ("a x ..." per line), list every
// existing word that takes part in a forbidden triple with x (x in the first slot, same rules as
// cand.c): for bad (b,c), every compatible (y,z) in L_b x L_c; for bad superset labels c, every
// z in L_c with z a superset of x.
// Output per candidate: "a x | b:y,c:z | ... | S c:z | ..."  (pairs are unordered-deduplicated).
// Usage: conf l0..l11 < candidates > conflicts
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int SRC[16]={0,1,0,1,2,0,2,2,3,3,3,2}, DST[16]={1,1,0,0,0,2,2,3,0,2,3,1}; static int NL=12; // env EXTRA="s:d,..." as in cand.c
static const char *RS[12]={"000","001","003","012","022","023","111","122","133","222","223","333"};
static int inR(int a,int b,int c){int t[3]={a,b,c};for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(t[j]<t[i]){int x=t[i];t[i]=t[j];t[j]=x;}
  for(int i=0;i<12;i++){ if(RS[i][0]-'0'==t[0]&&RS[i][1]-'0'==t[1]&&RS[i][2]-'0'==t[2]) return 1; } return 0;}
static int cmp(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static u64 *Lv[16]; static long Ln[16];
static long splitp(const u64*v,long lo,long hi,int bit){u64 m=1ULL<<bit;long l=lo,h=hi;while(l<h){long md=l+(h-l)/2;if(v[md]&m)h=md;else l=md+1;}return l;}
static u64 X; static const u64 *B,*C; static int lb,lc;
static void walk(long b0,long b1,long c0,long c1,int bit){
  if(b0>=b1||c0>=c1) return;
  if(bit<0){ for(long i=b0;i<b1;i++)for(long j=c0;j<c1;j++){ printf(" | %d:%llu,%d:%llu",lb,(unsigned long long)B[i],lc,(unsigned long long)C[j]); } return; }
  long bm=splitp(B,b0,b1,bit), cm=splitp(C,c0,c1,bit);
  if((X>>bit)&1){ // x has 1: allowed patterns 100, 111
    walk(b0,bm,c0,cm,bit-1); walk(bm,b1,cm,c1,bit-1);
  } else {        // x has 0: allowed 000, 010, 001
    walk(b0,bm,c0,cm,bit-1); walk(bm,b1,c0,cm,bit-1); walk(b0,bm,cm,c1,bit-1);
  }
}
int main(int argc,char**argv){
  { const char*e=getenv("EXTRA"); if(e&&*e){ int s,d,n; while(sscanf(e,"%d:%d%n",&s,&d,&n)==2){ SRC[NL]=s; DST[NL]=d; NL++; e+=n; if(*e==',') e++; else break; } } }
  if(argc!=1+NL){fprintf(stderr,"usage\n");return 2;}
  for(int t=0;t<NL;t++){ long cap=1024; Lv[t]=malloc(cap*8); Ln[t]=0; FILE*f=fopen(argv[1+t],"r"); unsigned long long x;
    while(fscanf(f,"%llu",&x)==1){ if(Ln[t]==cap){cap*=2;Lv[t]=realloc(Lv[t],cap*8);} Lv[t][Ln[t]++]=x; } fclose(f); qsort(Lv[t],Ln[t],8,cmp); }
  char line[256];
  while(fgets(line,sizeof line,stdin)){
    int a; unsigned long long x; if(sscanf(line,"%d %llu",&a,&x)!=2) continue; X=x;
    printf("%d %llu",a,x);
    for(int b=0;b<NL;b++)for(int c=b;c<NL;c++){ // unordered pair; R and badness are symmetric in (b,c)
      if(!inR(SRC[a],SRC[b],SRC[c])) continue;
      int da=DST[a],db=DST[b],dc=DST[c];
      if(inR(da,db,dc) && !(da==db&&db==dc)) continue;
      B=Lv[b];C=Lv[c];lb=b;lc=c; walk(0,Ln[b],0,Ln[c],23);
    }
    for(int c=0;c<NL;c++){
      if(!inR(SRC[a],SRC[a],SRC[c])) continue;
      int da=DST[a],dc=DST[c];
      if(inR(da,da,dc) && da!=dc) continue;
      for(long j=0;j<Ln[c];j++) if((Lv[c][j]&x)==x) printf(" | S %d:%llu",c,(unsigned long long)Lv[c][j]);
    }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
