/* Conflict hypergraph for exchanges under a fixed relation R.
   usage: hyp49 AUT RFILE CANDS VARS_OUT HYP_OUT
   CANDS: lines "i a x" (or "F i a x g s" from scan49 FEW mode); words to consider adding.
   Variables: every existing (edge, word), then every candidate (edge, word).
   A violation is an ordered triple of variables u, v, w (repeats allowed) on edges
   (i,a), (j,b), (k,c) with (i,j,k) in R, compatible words (no coordinate with exactly two ones),
   and either (a,b,c) not in R, or a = b = c and not (u = v = w).
   Writes every violation set {u,v,w} (size 2 or 3) that contains at least one candidate,
   once, as sorted ids. R and compatibility are symmetric, so it is enough to put a candidate
   first. Existing words alone have no violation if the automaton is valid for R (checked:
   the program also counts violations among existing words only and reports them). */
#include "aut49.h"
#include <stdint.h>
#include <string.h>
static Aut A;
static int RR[MAXS][MAXS][MAXS];
static int P3[NW];
typedef struct { int i, a, x, cand; } Var;
static Var *V; static int nv;
static int *lst[MAXS][MAXS], nl[MAXS][MAXS];      /* variable ids per edge */
static uint8_t *tab[MAXS][MAXS];                  /* ternary presence counts (saturating) */
typedef struct { int a, b, c; } H;
static H *hs; static long nh, caph;
static void addh(int u, int v, int w) {
  int t; if (u > v) { t = u; u = v; v = t; } if (v > w) { t = v; v = w; w = t; } if (u > v) { t = u; u = v; v = t; }
  if (u == v) { u = v; v = w; w = -1; } else if (v == w) { w = -1; }
  if (nh == caph) { caph = caph ? 2 * caph : 1 << 20; hs = realloc(hs, sizeof(H) * caph); }
  hs[nh].a = u; hs[nh].b = v; hs[nh].c = w; nh++;
}
static int cmph(const void *p, const void *q) {
  const H *x = p, *y = q;
  if (x->a != y->a) return x->a < y->a ? -1 : 1;
  if (x->b != y->b) return x->b < y->b ? -1 : 1;
  if (x->c != y->c) return x->c < y->c ? -1 : 1;
  return 0;
}
static int bad(int a, int b, int c, int u, int v, int w) {
  if (a == b && b == c) return !(u == v && v == w);
  return !RR[a][b][c];
}
int main(int argc, char **argv) {
  if (argc != 6) die("usage: hyp49 AUT RFILE CANDS VARS_OUT HYP_OUT");
  read_aut(argv[1], &A);
  FILE *f = fopen(argv[2], "r"); if (!f) die("R");
  int p, q, r; while (fscanf(f, "%d %d %d", &p, &q, &r) == 3) RR[p][q][r] = 1; fclose(f);
  int n = A.n;
  int pw = 1; for (int b = 0; b < NB; b++) { for (int m = 0; m < NW; m++) if (m >> b & 1) P3[m] += pw; pw *= 3; }
  int N3 = pw;
  int cap = 1 << 16; V = malloc(sizeof(Var) * cap);
  for (int e = 0; e < A.ne; e++) for (int t = 0; t < A.cnt[e]; t++) {
    if (nv == cap) { cap *= 2; V = realloc(V, sizeof(Var) * cap); }
    V[nv++] = (Var){A.src[e], A.dst[e], A.w[e][t], 0}; }
  int nex = nv;
  f = fopen(argv[3], "r"); if (!f) die("cands");
  char line[256];
  while (fgets(line, sizeof line, f)) {
    int i, a, x; char *s = line; if (*s == 'F') s++;
    if (sscanf(s, "%d %d %d", &i, &a, &x) != 3) continue;
    int dup = 0, e = A.eid[i][a];
    if (e >= 0) for (int t = 0; t < A.cnt[e]; t++) if (A.w[e][t] == x) dup = 1;
    for (int v = nex; v < nv && !dup; v++) if (V[v].i == i && V[v].a == a && V[v].x == x) dup = 1;
    if (dup) continue;
    if (nv == cap) { cap *= 2; V = realloc(V, sizeof(Var) * cap); }
    V[nv++] = (Var){i, a, x, 1};
  }
  fclose(f);
  for (int v = 0; v < nv; v++) nl[V[v].i][V[v].a]++;
  for (int i = 0; i < n; i++) for (int a = 0; a < n; a++) if (nl[i][a]) {
    lst[i][a] = malloc(sizeof(int) * nl[i][a]); nl[i][a] = 0;
    tab[i][a] = calloc(N3, 1);
  }
  for (int v = 0; v < nv; v++) {
    int i = V[v].i, a = V[v].a, z = V[v].x; lst[i][a][nl[i][a]++] = v;
    for (int m = 0; m < NW; m++) { uint8_t *c = &tab[i][a][P3[m] + P3[z & m]]; if (*c < 255) (*c)++; }
  }
  fprintf(stderr, "variables: %d existing, %d candidates\n", nex, nv - nex);
  long exviol = 0;
  for (int u = 0; u < nv; u++) {
    int i = V[u].i, a = V[u].a, x = V[u].x;
    for (int j = 0; j < n; j++) for (int b = 0; b < n; b++) {
      if (!nl[j][b]) continue;
      for (int s = 0; s < nl[j][b]; s++) {
        int v = lst[j][b][s];
        if (!V[u].cand && (V[v].cand || v < u)) continue;
        int y = V[v].x, m = x | y, val = x & y, cell = P3[m] + P3[val];
        for (int k = 0; k < n; k++) {
          if (!RR[i][j][k]) continue;
          for (int c = 0; c < n; c++) {
            if (!nl[k][c] || !tab[k][c][cell]) continue;
            if (!(a == b && b == c) && RR[a][b][c]) continue;
            for (int t = 0; t < nl[k][c]; t++) {
              int w = lst[k][c][t];
              if ((V[w].x & m) != val) continue;
              if (!bad(a, b, c, u, v, w)) continue;
              if (V[u].cand) addh(u, v, w);
              else if (!V[w].cand) exviol++;
            }
          }
        }
      }
    }
  }
  qsort(hs, nh, sizeof(H), cmph);
  long m2 = 0;
  for (long t = 0; t < nh; t++) if (!t || cmph(&hs[t], &hs[m2 - 1])) hs[m2++] = hs[t];
  nh = m2;
  FILE *fv = fopen(argv[4], "w");
  for (int v = 0; v < nv; v++) fprintf(fv, "%d %d %d %d %d\n", v, V[v].i, V[v].a, V[v].x, V[v].cand);
  fclose(fv);
  FILE *fh = fopen(argv[5], "w");
  long n2 = 0, n3 = 0;
  for (long t = 0; t < nh; t++) {
    if (hs[t].c < 0) { fprintf(fh, "%d %d\n", hs[t].a, hs[t].b); n2++; }
    else { fprintf(fh, "%d %d %d\n", hs[t].a, hs[t].b, hs[t].c); n3++; }
  }
  fclose(fh);
  fprintf(stderr, "hyperedges with a candidate: %ld pairs, %ld triples; violations among existing words: %ld\n", n2, n3, exviol);
  return exviol ? 1 : 0;
}
