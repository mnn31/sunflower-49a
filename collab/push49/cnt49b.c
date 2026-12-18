/* Counter 2 for the 10-state automaton, from the definition: a coordinate has exactly two
   ones iff it lies in (x&y)|(x&z)|(y&z) but not in x&y&z. Plain triple loop per edge triple.
   usage: cnt49b AUT -> same output format as cnt49. */
#include "aut49.h"
static Aut A;
int main(int argc, char **argv) {
  if (argc != 2) die("usage: cnt49b AUT");
  read_aut(argv[1], &A);
  int E = A.ne;
  for (int e1 = 0; e1 < E; e1++) for (int e2 = 0; e2 < E; e2++) for (int e3 = 0; e3 < E; e3++) {
    unsigned long long s = 0;
    for (int i = 0; i < A.cnt[e1]; i++) for (int j = 0; j < A.cnt[e2]; j++) {
      unsigned x = A.w[e1][i], y = A.w[e2][j];
      for (int k = 0; k < A.cnt[e3]; k++) {
        unsigned z = A.w[e3][k];
        s += ((((x & y) | (x & z) | (y & z)) & ~(x & y & z) & 0x7fffu) == 0);
      }
    }
    printf("%d %d %d %llu\n", e1, e2, e3, s);
  }
  return 0;
}
