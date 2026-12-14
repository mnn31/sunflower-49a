/* Exhaustive checker for property P on a family of subsets of a <=32-point set:
   for all A,B,C in F: A&B == A&C == B&C  =>  A == B == C.
   Equivalent to: distinct, antichain, and no 3 distinct sets with equal pairwise intersections.
   Algorithm: for each i, A=F[i]; for every j<i classify X=F[j] by trace t=X&A.
   {A,X,Y} (X,Y<i) is a sunflower iff X&A==Y&A and (X&~A)&(Y&~A)==0.
   Each unordered triple is found exactly when A is its max-index element.
   Antichain: for j<i test X subset A or A subset X.
   Usage: chk file  (one decimal mask per line). Exit 0 = P holds, 1 = violation. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <immintrin.h>
static int cmpu(const void*a,const void*b){uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); if(!f){perror("open");return 2;}
  size_t cap=1<<20,n=0; uint32_t*F=malloc(cap*4); unsigned long long v;
  while(fscanf(f,"%llu",&v)==1){ if(v>=(1ULL<<32)){fprintf(stderr,"too big\n");return 2;} if(n==cap){cap*=2;F=realloc(F,cap*4);} F[n++]=(uint32_t)v; }
  fclose(f);
  uint32_t*S=malloc(n*4); for(size_t i=0;i<n;i++)S[i]=F[i]; qsort(S,n,4,cmpu);
  for(size_t i=1;i<n;i++) if(S[i]==S[i-1]){printf("DUPLICATE %u\n",S[i]);return 1;}
  free(S);
  int32_t*head=malloc(sizeof(int32_t)<<26); for(size_t k=0;k<(1u<<26);k++)head[k]=-1; /* enough for |A|<=26 */
  int32_t*nxt=malloc(n*4); uint32_t*key=malloc(n*4);
  unsigned long long coll=0;
  for(size_t i=0;i<n;i++){
    uint32_t A=F[i];
    for(size_t j=0;j<i;j++){
      uint32_t X=F[j];
      if((X&A)==X || (X&A)==A){printf("CONTAINMENT %u %u\n",X,A);return 1;}
      uint32_t t=_pext_u32(X,A), o=X&~A;
      key[j]=t;
      for(int32_t k=head[t];k>=0;k=nxt[k]){ coll++; if(((F[k]&~A)&o)==0){printf("SUNFLOWER %u %u %u\n",A,F[k],X);return 1;} }
      nxt[j]=head[t]; head[t]=(int32_t)j;
    }
    for(size_t j=0;j<i;j++) head[key[j]]=-1;
    if(argc>2 && i%5000==0){fprintf(stderr,"i=%zu coll=%llu\n",i,coll);}
  }
  printf("OK n=%zu P holds; in-class pair tests=%llu\n",n,coll);
  return 0;
}
