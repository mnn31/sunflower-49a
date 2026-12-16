/* Own counter for the 15-bit four-state candidate.
   usage: count15 DIR   (reads DIR/0.txt .. DIR/15.txt)
   For each ordered triple (A,B,C) of lists, counts ordered word triples
   (a,b,c) in A x B x C, repeats included, with no coordinate having exactly
   two ones. Pairwise rule: c must equal a&b on the bits of a|b and is free
   elsewhere. Also checks: words in [0, 2^15), no repeats inside a list.
   Output: "A B C count", C fastest. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NL 16
static int w[NL][1 << 15], n[NL];
static unsigned long long cnt[NL][NL][NL];
int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: count15 DIR\n"); return 2; }
  for (int l = 0; l < NL; l++) {
    char p[4096]; snprintf(p, sizeof p, "%s/%d.txt", argv[1], l);
    FILE *f = fopen(p, "r"); if (!f) { perror(p); return 2; }
    static char seen[1 << 15]; memset(seen, 0, sizeof seen);
    long x;
    while (fscanf(f, "%ld", &x) == 1) {
      if (x < 0 || x >= (1 << 15)) { fprintf(stderr, "list %d: word %ld out of range\n", l, x); return 1; }
      if (seen[x]) { fprintf(stderr, "list %d: repeated word %ld\n", l, x); return 1; }
      seen[x] = 1; w[l][n[l]++] = (int)x;
    }
    if (!feof(f)) { fprintf(stderr, "list %d: bad token\n", l); return 1; }
    fclose(f);
  }
  /* all (list, word) entries for the third coordinate */
  for (int A = 0; A < NL; A++) for (int i = 0; i < n[A]; i++) {
    int a = w[A][i];
    for (int B = 0; B < NL; B++) for (int j = 0; j < n[B]; j++) {
      int b = w[B][j], m = a | b, v = a & b;
      for (int C = 0; C < NL; C++) {
        unsigned long long s = 0; const int *wc = w[C];
        for (int k = 0; k < n[C]; k++) s += ((wc[k] & m) == v);
        cnt[A][B][C] += s;
      }
    }
  }
  for (int A = 0; A < NL; A++) for (int B = 0; B < NL; B++) for (int C = 0; C < NL; C++)
    printf("%d %d %d %llu\n", A, B, C, cnt[A][B][C]);
  return 0;
}
