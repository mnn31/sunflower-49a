/* sfcheck.c -- independent checker for a family of subsets of [nb] given as decimal masks.
 *
 * Usage: sfcheck NBITS LP RP < masks
 *
 * Reports:
 *   - number of lines, number of distinct masks, max mask, whether all < 2^NBITS
 *   - port counts N[l][r] (l = LP in set, r = RP in set), counted with multiplicity
 *   - P  = number of ordered pairs (X,Y) of lines (with multiplicity) with X subset-or-equal Y
 *   - T[pl][pr] (64 entries): number of ordered triples of lines (with multiplicity) whose
 *     bit-patterns at every coordinate other than LP,RP have weight != 2 (i.e. pairwise
 *     intersections agree there), split by the 3-bit pattern at LP (pl) and at RP (pr).
 *     Pattern encoding: bit0 = first set, bit1 = second, bit2 = third.
 * Algorithm: binary trie on the masks with LP, RP moved to the top two levels, then a
 * simultaneous walk of three (resp. two) trie nodes, descending only along admissible
 * bit patterns. Every ordered triple of lines whose patterns are all admissible corresponds
 * to exactly one root-to-leaf path of node triples, and multiplicities are carried in the
 * leaf counts, so the counts are exact.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { int32_t ch[2]; int64_t cnt; } Node;
static Node *nodes; static int64_t nn = 0, cap = 0;
static int NB;
static int64_t T[8][8];
static int64_t Pcount = 0;

static int32_t newnode(void) {
    if (nn == cap) { cap = cap ? cap * 2 : 1 << 20; nodes = realloc(nodes, cap * sizeof(Node)); if (!nodes) { perror("realloc"); exit(2);} }
    nodes[nn].ch[0] = nodes[nn].ch[1] = -1; nodes[nn].cnt = 0; return (int32_t)nn++;
}

/* level d (0..NB-1) reads bit key>>(NB-1-d) of remapped key */
static void insert(uint64_t key) {
    int32_t x = 0; nodes[0].cnt++;
    for (int d = 0; d < NB; d++) {
        int b = (key >> (NB - 1 - d)) & 1;
        if (nodes[x].ch[b] < 0) { int32_t y = newnode(); nodes[x].ch[b] = y; }
        x = nodes[x].ch[b]; nodes[x].cnt++;
    }
}

static const int ADM[5][3] = {{0,0,0},{1,0,0},{0,1,0},{0,0,1},{1,1,1}};

static void walk3(int32_t x, int32_t y, int32_t z, int d, int pl, int pr) {
    if (d == NB) { T[pl][pr] += nodes[x].cnt * nodes[y].cnt * nodes[z].cnt; return; }
    if (d < 2) {
        for (int p = 0; p < 8; p++) {
            int a = p & 1, b = (p >> 1) & 1, c = (p >> 2) & 1;
            int32_t xx = nodes[x].ch[a], yy = nodes[y].ch[b], zz = nodes[z].ch[c];
            if (xx < 0 || yy < 0 || zz < 0) continue;
            if (d == 0) walk3(xx, yy, zz, d + 1, p, pr); else walk3(xx, yy, zz, d + 1, pl, p);
        }
        return;
    }
    for (int k = 0; k < 5; k++) {
        int32_t xx = nodes[x].ch[ADM[k][0]], yy = nodes[y].ch[ADM[k][1]], zz = nodes[z].ch[ADM[k][2]];
        if (xx < 0 || yy < 0 || zz < 0) continue;
        walk3(xx, yy, zz, d + 1, pl, pr);
    }
}

static void walk2(int32_t x, int32_t y, int d) { /* X subseteq Y: patterns 00, 01, 11 */
    if (d == NB) { Pcount += nodes[x].cnt * nodes[y].cnt; return; }
    static const int A2[3][2] = {{0,0},{0,1},{1,1}};
    for (int k = 0; k < 3; k++) {
        int32_t xx = nodes[x].ch[A2[k][0]], yy = nodes[y].ch[A2[k][1]];
        if (xx < 0 || yy < 0) continue;
        walk2(xx, yy, d + 1);
    }
}

static int cmpu(const void *a, const void *b) { uint64_t x = *(const uint64_t*)a, y = *(const uint64_t*)b; return x < y ? -1 : x > y; }

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: sfcheck NBITS LP RP\n"); return 2; }
    NB = atoi(argv[1]); int LP = atoi(argv[2]), RP = atoi(argv[3]);
    if (NB < 3 || NB > 62 || LP == RP || LP < 0 || RP < 0 || LP >= NB || RP >= NB) { fprintf(stderr, "bad args\n"); return 2; }
    size_t m = 0, mc = 1 << 16; uint64_t *v = malloc(mc * sizeof *v);
    char line[256]; int bad = 0;
    while (fgets(line, sizeof line, stdin)) {
        char *e; if (line[0] == '\n' || line[0] == 0) continue;
        for (char *p = line; *p && *p != '\n'; p++) if (*p < '0' || *p > '9') { bad = 1; }
        unsigned long long x = strtoull(line, &e, 10);
        if (m == mc) { mc *= 2; v = realloc(v, mc * sizeof *v); }
        v[m++] = x;
    }
    uint64_t mx = 0; int range_ok = 1;
    for (size_t i = 0; i < m; i++) { if (v[i] > mx) mx = v[i]; if (v[i] >> NB) range_ok = 0; }
    uint64_t *s = malloc(m * sizeof *s); memcpy(s, v, m * sizeof *s); qsort(s, m, sizeof *s, cmpu);
    size_t distinct = m ? 1 : 0; for (size_t i = 1; i < m; i++) if (s[i] != s[i-1]) distinct++;
    int64_t N[2][2] = {{0,0},{0,0}};
    for (size_t i = 0; i < m; i++) N[(v[i] >> LP) & 1][(v[i] >> RP) & 1]++;
    printf("lines %zu distinct %zu max %llu range_ok %d nonnumeric %d\n", m, distinct, (unsigned long long)mx, range_ok, bad);
    printf("N00 %lld N01 %lld N10 %lld N11 %lld\n", (long long)N[0][0], (long long)N[0][1], (long long)N[1][0], (long long)N[1][1]);
    if (!range_ok) { printf("RANGE FAIL\n"); return 1; }
    /* remap: LP -> top bit (level 0), RP -> level 1, other bits below in decreasing order */
    newnode();
    for (size_t i = 0; i < m; i++) {
        uint64_t x = v[i], key = 0; int pos = NB - 1;
        key |= ((x >> LP) & 1) << pos--; key |= ((x >> RP) & 1) << pos--;
        for (int b = NB - 1; b >= 0; b--) { if (b == LP || b == RP) continue; key |= ((x >> b) & 1) << pos--; }
        insert(key);
    }
    walk2(0, 0, 0);
    walk3(0, 0, 0, 0, 0, 0);
    printf("trie_nodes %lld\n", (long long)nn);
    printf("P %lld\n", (long long)Pcount);
    printf("T");
    for (int a = 0; a < 8; a++) for (int b = 0; b < 8; b++) printf(" %lld", (long long)T[a][b]);
    printf("\n");
    return 0;
}
