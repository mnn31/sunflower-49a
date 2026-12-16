/* Brute force over a small family: reads integers (sets as bit masks) from stdin,
   prints the number of members, the number of distinct members, and the number of
   compatible triples of three distinct members (must be 0 for property P). */
#include <stdio.h>
static unsigned long long x[1 << 20];
int main(void) {
  int n = 0; while (n < (1 << 20) && scanf("%llu", &x[n]) == 1) n++;
  long long dup = 0, bad = 0;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
    if (x[i] == x[j]) { dup++; continue; }
    unsigned long long m = x[i] | x[j], v = x[i] & x[j];
    for (int k = j + 1; k < n; k++)
      if (x[k] != x[i] && x[k] != x[j] && (x[k] & m) == v) bad++;
  }
  printf("members %d, equal pairs %lld, compatible distinct triples %lld\n", n, dup, bad);
  return 0;
}
