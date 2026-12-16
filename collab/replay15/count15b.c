/* Second own counter, written from the definition: a coordinate has exactly two
   ones iff it is in (a&b)|(a&c)|(b&c) but not in a&b&c. Loops over list triples
   directly. usage: count15b DIR. Output as count15. */
#include <stdio.h>
#include <stdlib.h>
#define NL 16
static int w[NL][1 << 15], n[NL];
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  for (int l = 0; l < NL; l++) {
    char p[4096]; snprintf(p, sizeof p, "%s/%d.txt", argv[1], l);
    FILE *f = fopen(p, "r"); if (!f) { perror(p); return 2; }
    int x; while (fscanf(f, "%d", &x) == 1) w[l][n[l]++] = x;
    fclose(f);
  }
  for (int A = 0; A < NL; A++) for (int B = 0; B < NL; B++) for (int C = 0; C < NL; C++) {
    unsigned long long s = 0;
    for (int i = 0; i < n[A]; i++) for (int j = 0; j < n[B]; j++) {
      unsigned a = w[A][i], b = w[B][j];
      for (int k = 0; k < n[C]; k++) {
        unsigned c = w[C][k];
        unsigned two = ((a & b) | (a & c) | (b & c)) & ~(a & b & c) & 0x7fffu;
        s += (two == 0);
      }
    }
    printf("%d %d %d %llu\n", A, B, C, s);
  }
  return 0;
}
