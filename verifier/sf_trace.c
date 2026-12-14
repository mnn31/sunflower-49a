// Independent 3-sunflower checker (trace grouping). For each A, two other sets B,C form a
// sunflower with A iff B&A == C&A and (B&~A) & (C&~A) == 0.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
#include <string.h>
static uint32_t *F; static int n; static int NT; static long long hits=0, work=0; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
#define HB 18
static int cmp(const void*p,const void*q){ uint32_t a=*(uint32_t*)p,b=*(uint32_t*)q; return a<b?-1:a>b; }
static void *run(void *arg){
  long t=(long)arg; int H=1<<HB; int *head=malloc(sizeof(int)*H), *nxt=malloc(sizeof(int)*n); uint32_t *key=malloc(4*H);
  int *used=malloc(sizeof(int)*H); long long w=0, h=0;
  for(int i=0;i<H;i++) head[i]=-1;
  for(int a=t;a<n;a+=NT){
    uint32_t A=F[a]; int nu=0;
    for(int s=0;s<n;s++){ if(s==a) continue; uint32_t k=F[s]&A; uint32_t hh=(k*2654435761u)>>(32-HB);
      while(head[hh]!=-1 && key[hh]!=k) hh=(hh+1)&(H-1);
      if(head[hh]==-1){ key[hh]=k; used[nu++]=hh; nxt[s]=-1; } else nxt[s]=head[hh];
      // check s against existing group members
      for(int q=head[hh]; q!=-1; q=nxt[q]){ w++; if(((F[q]&F[s])&~A)==0){ h++; if(h<5) fprintf(stderr,"SUNFLOWER %x %x %x\n",A,F[q],F[s]); } }
      head[hh]=s; }
    for(int i=0;i<nu;i++) head[used[i]]=-1;
  }
  pthread_mutex_lock(&mu); hits+=h; work+=w; pthread_mutex_unlock(&mu); return 0;
}
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); NT=atoi(v[2]); F=malloc(4*200000); unsigned x; while(fscanf(f,"%u",&x)==1) F[n++]=x;
  // distinct + antichain + range
  long long dup=0, chain=0, big=0;
  for(int i=0;i<n;i++){ if(F[i]>>26) big++; }
  // sort to check duplicates
  uint32_t *G=malloc(4*n); memcpy(G,F,4*n);
  qsort(G,n,4,cmp); for(int i=1;i<n;i++) if(G[i]==G[i-1]) dup++;
  long long N[4]={0}; for(int i=0;i<n;i++) N[(F[i]&1)*2+((F[i]>>1)&1)]++;
  printf("n=%d out_of_range=%lld duplicates=%lld  ports(b0,b1): 00=%lld 01=%lld 10=%lld 11=%lld\n",n,big,dup,N[0],N[1],N[2],N[3]);
  pthread_t th[64]; for(long t=0;t<NT;t++) pthread_create(&th[t],0,run,(void*)t); for(int t=0;t<NT;t++) pthread_join(th[t],0);
  printf("sunflower_hits=%lld pair_checks=%lld\n",hits,work);
  return 0; }
