/* count_indep: counts compatible word triples (x,y,z) per ordered edge triple.
 * Usage: count_indep FILE > counts.txt ;  count_indep --selftest
 *
 * Compatible: no bit position (0..14) where exactly two of x,y,z are 1.
 * Reference test (compat_ref): loop over the 15 bits and count ones directly.
 * Fast test (compat_fast): per bit, with a=x&y, o=x|y:
 *   "at least two" bits  M = a | (z & o)   (maj(x,y,z))
 *   "all three" bits     A = a & z
 * Exactly-two bits = M & ~A (A is always a subset of M). So compatible iff M == A.
 * The selftest verifies compat_fast == compat_ref on all 2^9 combos per bit-pattern
 * space of a few bits plus random words, and the full counter against a direct one.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int c; uint16_t *w; } Edge;

static int compat_ref(unsigned x, unsigned y, unsigned z) {
    for (int b = 0; b < 15; b++) {
        int s = ((x >> b) & 1) + ((y >> b) & 1) + ((z >> b) & 1);
        if (s == 2) return 0;
    }
    return 1;
}
static inline int compat_fast(unsigned x, unsigned y, unsigned z) {
    unsigned a = x & y, o = x | y;
    return (a | (z & o)) == (a & z);
}

static int die(const char *m) { fprintf(stderr, "error: %s\n", m); exit(1); return 1; }

static long rd(FILE *f, const char *what) {
    long v;
    if (fscanf(f, "%ld", &v) != 1) { fprintf(stderr, "error: cannot read %s\n", what); exit(1); }
    return v;
}

/* count for edge triple using fast test */
static uint64_t count_fast(const Edge *p, const Edge *q, const Edge *r) {
    uint64_t tot = 0;
    for (int i = 0; i < p->c; i++)
        for (int j = 0; j < q->c; j++) {
            uint32_t a = (uint32_t)p->w[i] & q->w[j], o = (uint32_t)p->w[i] | q->w[j];
            uint32_t cnt = 0;
            for (int k = 0; k < r->c; k++) {
                uint32_t z = r->w[k];
                cnt += ((a | (z & o)) == (a & z));
            }
            tot += cnt;
        }
    return tot;
}
static uint64_t count_ref(const Edge *p, const Edge *q, const Edge *r) {
    uint64_t tot = 0;
    for (int i = 0; i < p->c; i++)
        for (int j = 0; j < q->c; j++)
            for (int k = 0; k < r->c; k++)
                tot += compat_ref(p->w[i], q->w[j], r->w[k]);
    return tot;
}

static int selftest(void) {
    /* exhaustive on all 3-bit patterns replicated, plus random 15-bit words */
    for (unsigned x = 0; x < 8; x++) for (unsigned y = 0; y < 8; y++) for (unsigned z = 0; z < 8; z++)
        if (compat_fast(x, y, z) != compat_ref(x, y, z)) { puts("SELFTEST FAIL (small)"); return 1; }
    srand(12345);
    for (int t = 0; t < 2000000; t++) {
        unsigned x = rand() & 0x7fff, y = rand() & 0x7fff, z = rand() & 0x7fff;
        if (rand() % 3 == 0) y = x & (rand() & 0x7fff);
        if (compat_fast(x, y, z) != compat_ref(x, y, z)) { puts("SELFTEST FAIL (random)"); return 1; }
    }
    enum { E = 6 };
    Edge e[E];
    for (int i = 0; i < E; i++) {
        e[i].c = 1 + rand() % 40;
        e[i].w = malloc(sizeof(uint16_t) * 64);
        for (int k = 0; k < e[i].c; k++) e[i].w[k] = (uint16_t)(rand() & 0x7fff); /* repeats irrelevant here */
    }
    for (int a = 0; a < E; a++) for (int b = 0; b < E; b++) for (int c = 0; c < E; c++)
        if (count_fast(&e[a], &e[b], &e[c]) != count_ref(&e[a], &e[b], &e[c])) {
            puts("SELFTEST FAIL (counts)"); return 1;
        }
    for (int i = 0; i < E; i++) free(e[i].w);
    puts("SELFTEST PASS");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) return selftest();
    if (argc != 2) { fprintf(stderr, "usage: %s FILE | --selftest\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) die("cannot open file");
    long n = rd(f, "n");
    if (n < 0 || n > 16) die("n out of range");
    long T = rd(f, "T");
    if (T < 0) die("T negative");
    for (long t = 0; t < T; t++) { rd(f, "triple"); rd(f, "triple"); rd(f, "triple"); }
    long E = rd(f, "E");
    if (E < 0 || E > 100000) die("E out of range");
    Edge *e = calloc(E ? E : 1, sizeof(Edge));
    if (!e) die("alloc");
    for (long i = 0; i < E; i++) {
        long s = rd(f, "edge source"), a = rd(f, "edge target"), c = rd(f, "word count");
        if (s < 0 || s >= n || a < 0 || a >= n) die("edge state out of range");
        if (c < 0) die("negative word count");
        e[i].c = (int)c;
        e[i].w = malloc(sizeof(uint16_t) * (c ? c : 1));
        if (!e[i].w) die("alloc");
        for (long k = 0; k < c; k++) {
            long w = rd(f, "word");
            if (w < 0 || w >= 32768) die("word out of range");
            for (long m = 0; m < k; m++)
                if (e[i].w[m] == w) die("repeated word within edge");
            e[i].w[k] = (uint16_t)w;
        }
    }
    long junk;
    if (fscanf(f, "%ld", &junk) == 1) die("trailing data");
    int ch;
    while ((ch = fgetc(f)) != EOF) if (ch > ' ') die("trailing data");
    fclose(f);
    for (long a = 0; a < E; a++) for (long b = 0; b < E; b++) for (long c = 0; c < E; c++)
        printf("%ld %ld %ld %llu\n", a, b, c, (unsigned long long)count_fast(&e[a], &e[b], &e[c]));
    return 0;
}
