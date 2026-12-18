/* Counter 1 for the 10-state automaton: for every ordered triple of edges (e1,e2,e3),
   the number of ordered word triples (x,y,z), repeats included, with no coordinate having
   exactly two ones. Pairwise rule with ternary lookup: z must equal x&y on x|y.
   T3[e][tern(m,v)] = #{z in e : z & m == v}, tern = sum over bits of digit*3^b with
   digit 0 (bit not in m), 1 (in m, v=0), 2 (in m, v=1).
   usage: cnt49 AUT  -> lines "e1 e2 e3 count" (edge index order of the file), all E^3 lines. */
#include "aut49.h"
#include <stdint.h>
#include <string.h>
static Aut A;
static int P3[NW];
int main(int argc, char **argv) {
  if (argc != 2) die("usage: cnt49 AUT");
  read_aut(argv[1], &A);
  int pw = 1; for (int b = 0; b < NB; b++) { for (int m = 0; m < NW; m++) if (m >> b & 1) P3[m] += pw; pw *= 3; }
  int N3 = pw; /* 3^15 */
  uint16_t *T = malloc(sizeof(uint16_t) * N3);
  int E = A.ne;
  unsigned long long *C = calloc((size_t)E * E * E, sizeof *C);
  for (int e3 = 0; e3 < E; e3++) {
    memset(T, 0, sizeof(uint16_t) * N3);
    for (int k = 0; k < A.cnt[e3]; k++) { int z = A.w[e3][k];
      for (int m = 0; m < NW; m++) T[P3[m] + P3[z & m]]++; }
    for (int e1 = 0; e1 < E; e1++) for (int e2 = 0; e2 < E; e2++) {
      unsigned long long s = 0;
      for (int i = 0; i < A.cnt[e1]; i++) { int x = A.w[e1][i];
        for (int j = 0; j < A.cnt[e2]; j++) { int y = A.w[e2][j];
          s += T[P3[x | y] + P3[x & y]]; } }
      C[((size_t)e1 * E + e2) * E + e3] = s;
    }
  }
  for (int e1 = 0; e1 < E; e1++) for (int e2 = 0; e2 < E; e2++) for (int e3 = 0; e3 < E; e3++)
    printf("%d %d %d %llu\n", e1, e2, e3, C[((size_t)e1 * E + e2) * E + e3]);
  return 0;
}
