/* Shared reader for the 10-state 15-bit automaton format (Du / Wright):
   line 1: n; line 2: T; T lines "i j k" (allowed ordered triples);
   then E; E lines "i a count w1 ... wcount" (edge i -> a, 15-bit words, low bit first). */
#include <stdio.h>
#include <stdlib.h>
#define MAXS 16
#define MAXE (MAXS * MAXS)
#define NB 15
#define NW (1 << NB)
typedef struct {
  int n, nt, ne;
  int tri[MAXS * MAXS * MAXS][3];
  int src[MAXE], dst[MAXE], cnt[MAXE];
  int *w[MAXE];
  int R[MAXS][MAXS][MAXS];
  int eid[MAXS][MAXS]; /* -1 if no edge */
} Aut;
static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(1); }
static void read_aut(const char *path, Aut *A) {
  FILE *f = fopen(path, "r"); if (!f) die("cannot open automaton");
  if (fscanf(f, "%d %d", &A->n, &A->nt) != 2 || A->n > MAXS) die("bad header");
  for (int i = 0; i < MAXS; i++) for (int j = 0; j < MAXS; j++) {
    A->eid[i][j] = -1; for (int k = 0; k < MAXS; k++) A->R[i][j][k] = 0; }
  for (int t = 0; t < A->nt; t++) {
    int *p = A->tri[t];
    if (fscanf(f, "%d %d %d", &p[0], &p[1], &p[2]) != 3) die("bad triple");
    for (int q = 0; q < 3; q++) if (p[q] < 0 || p[q] >= A->n) die("triple state out of range");
    A->R[p[0]][p[1]][p[2]] = 1;
  }
  if (fscanf(f, "%d", &A->ne) != 1 || A->ne > MAXE) die("bad edge count");
  for (int e = 0; e < A->ne; e++) {
    if (fscanf(f, "%d %d %d", &A->src[e], &A->dst[e], &A->cnt[e]) != 3) die("bad edge line");
    if (A->src[e] < 0 || A->src[e] >= A->n || A->dst[e] < 0 || A->dst[e] >= A->n) die("edge state");
    if (A->eid[A->src[e]][A->dst[e]] != -1) die("repeated edge");
    A->eid[A->src[e]][A->dst[e]] = e;
    A->w[e] = malloc(sizeof(int) * (A->cnt[e] + 1));
    static char seen[NW];
    for (int x = 0; x < NW; x++) seen[x] = 0;
    for (int k = 0; k < A->cnt[e]; k++) {
      if (fscanf(f, "%d", &A->w[e][k]) != 1) die("bad word");
      int x = A->w[e][k];
      if (x < 0 || x >= NW) die("word out of range");
      if (seen[x]) die("repeated word in a list");
      seen[x] = 1;
    }
  }
  int extra; if (fscanf(f, "%d", &extra) == 1) die("trailing data");
  fclose(f);
}
