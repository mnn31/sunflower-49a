/* Single-word scan under a fixed relation R (FEW=T env: print blocked words with few blocks).
   usage: scan49 AUT RSRC [RDST] [i a]   (lines "i j k"; RDST defaults to RSRC; default: all n*n edges)
   With RDST != RSRC this is a relaxed scan: sources from RSRC, destinations judged by RDST.
   For each edge i -> a (existing or new) prints "i a x" for every word x not on that edge
   such that adding x alone keeps the layer condition for R:
   (A) no compatible (x,y,z), y on (j,b), z on (k,c), with (i,j,k) in R and either
       (a,b,c) not in R or a = b = c (x is new, so the three words cannot all be equal);
   (B) no z on (k,c) with z a superset of x (then (x,x,z) is compatible), with (i,i,k) in R and
       either (a,a,c) not in R or c = a.
   (x,x,x) is always fine. Permutations are covered because R and compatibility are symmetric.
   (A) marks one ternary cell per pair (y,z) (bit forced 1 where y=z=1, forced 0 where y!=z,
   free where y=z=0) and pushes free digits down to both values; x is blocked iff its binary
   cell is marked. (B) is a subset closure. */
#include "aut49.h"
#include <string.h>
static Aut A;
static int P3[NW];
static int RR[MAXS][MAXS][MAXS], RD[MAXS][MAXS][MAXS];
static void readrel(const char *p, int (*X)[MAXS][MAXS]) {
  FILE *f = fopen(p, "r"); if (!f) die("cannot open relation");
  int a, b, c; while (fscanf(f, "%d %d %d", &a, &b, &c) == 3) X[a][b][c] = 1;
  fclose(f);
}
int main(int argc, char **argv) {
  if (argc < 3 || argc > 6) die("usage: scan49 AUT RSRC [RDST] [i a]");
  read_aut(argv[1], &A);
  readrel(argv[2], RR);
  int has_dst = (argc == 4 || argc == 6);
  readrel(has_dst ? argv[3] : argv[2], RD);
  int n = A.n;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int k = 0; k < n; k++)
    if ((RR[i][j][k] && !(RR[i][k][j] && RR[j][i][k])) || (RD[i][j][k] && !(RD[i][k][j] && RD[j][i][k]))) die("relation not symmetric");
  int pw = 1; for (int b = 0; b < NB; b++) { for (int m = 0; m < NW; m++) if (m >> b & 1) P3[m] += pw; pw *= 3; }
  int N3 = pw;
  unsigned *T = malloc(sizeof(unsigned) * N3);
  static unsigned sc[NW];
  int few = getenv("FEW") ? atoi(getenv("FEW")) : 0;
  static unsigned char onedge[NW];
  int ilo = 0, ihi = n, alo = 0, ahi = n;
  if (argc >= 5) { int o = has_dst ? 4 : 3; ilo = atoi(argv[o]); ihi = ilo + 1; alo = atoi(argv[o + 1]); ahi = alo + 1; }
  for (int i = ilo; i < ihi; i++) for (int a = alo; a < ahi; a++) {
    memset(T, 0, sizeof(unsigned) * N3); memset(sc, 0, sizeof sc); memset(onedge, 0, NW);
    int e0 = A.eid[i][a];
    if (e0 >= 0) for (int t = 0; t < A.cnt[e0]; t++) onedge[A.w[e0][t]] = 1;
    long marks = 0;
    for (int j = 0; j < n; j++) for (int k = 0; k < n; k++) {
      if (!RR[i][j][k]) continue;
      for (int b = 0; b < n; b++) { int e1 = A.eid[j][b]; if (e1 < 0) continue;
        for (int c = 0; c < n; c++) { int e2 = A.eid[k][c]; if (e2 < 0) continue;
          if (RD[a][b][c] && !(a == b && b == c)) continue;
          for (int s = 0; s < A.cnt[e1]; s++) { int y = A.w[e1][s];
            for (int t = 0; t < A.cnt[e2]; t++) { int z = A.w[e2][t];
              T[P3[y & z] + 2 * P3[(~(y | z)) & (NW - 1)]]++; marks++; } } } }
    }
    for (int k = 0; k < n; k++) { if (!RR[i][i][k]) continue;
      for (int c = 0; c < n; c++) { int e2 = A.eid[k][c]; if (e2 < 0) continue;
        if (RD[a][a][c] && c != a) continue;
        for (int t = 0; t < A.cnt[e2]; t++) sc[A.w[e2][t]]++; } }
    /* push free digits (2) down to 0 and 1 */
    for (int b = 0, st = 1; b < NB; b++, st *= 3)
      for (int base = 0; base < N3; base += 3 * st)
        for (int r = 0; r < st; r++) {
          unsigned v = T[base + 2 * st + r];
          if (v) { T[base + r] += v; T[base + st + r] += v; }
        }
    /* superset sums: sc[m] = number of listed z (with multiplicity) containing m */
    for (int b = 0; b < NB; b++) for (int m = 0; m < NW; m++) if (m >> b & 1) sc[m ^ (1 << b)] += sc[m];
    int cntok = 0;
    for (int x = 0; x < NW; x++) {
      if (onedge[x]) continue;
      unsigned g = T[P3[x]], sv = sc[x];
      if (!g && !sv) { printf("%d %d %d\n", i, a, x); cntok++; }
      else if (few && g + sv <= (unsigned)few) printf("F %d %d %d %u %u\n", i, a, x, g, sv);
    }
    fprintf(stderr, "edge %d -> %d: %d words now, %ld pair marks, %d admissible new words\n",
            i, a, e0 >= 0 ? A.cnt[e0] : 0, marks, cntok);
  }
  return 0;
}
