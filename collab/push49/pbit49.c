/* p-bit Gibbs sampler for the exchange problem (higher-order Ising / hypergraph independent set).
   usage: pbit49 VARS HYP SENS MODE SEED SWEEPS [OUT]
     VARS: "id i a x cand" (hyp49), HYP: hyperedges (2 or 3 ids), SENS: "i a value" (rel49 --sens)
     MODE: pt (parallel tempering, 32 replicas, beta from 0.3 / median candidate value) or pa (population annealing, 256 replicas,
           started from the current state at beta = 1 / median candidate value)
   Each sweep: one exchange p-bit move per candidate (see exch), then single-spin p-bits.
   Spins s_v in {0,1}. Energy E(s) = - sum_v h_v s_v + J * sum_H prod_{u in H} s_u,
   h_v = value of one word on the edge of v (first-order Perron sensitivity, in units of 1e-12),
   J = 4 * max h over variables in some hyperedge. A p-bit sets s_v = 1 with probability
   sigmoid(beta * (h_v - J * #{H containing v with all other members on})).
   Start: existing words on, candidates off (the current feasible automaton).
   Reports the best feasible state (no hyperedge fully on) by first-order gain
   sum_{cand on} h - sum_{existing off} h, and writes its changes to OUT as "+ i a x" / "- i a x". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static int nv, nh, *hsz, *hm;          /* hyperedge members: hm[3*t..] */
static int *vi, *va, *vx, *vc; static double *h;
static int *inc, *incs;                /* incidence lists (CSR) */
static uint64_t rs;
static inline double urand(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (rs >> 11) * (1.0 / 9007199254740992.0); }
typedef struct { unsigned char *s; int *on; long full; double obj; } Rep;
static double J;
static void rinit(Rep *r) {
  r->s = malloc(nv); r->on = calloc(nh, sizeof(int)); r->full = 0; r->obj = 0;
  for (int v = 0; v < nv; v++) r->s[v] = !vc[v];
  for (int t = 0; t < nh; t++) { for (int q = 0; q < hsz[t]; q++) r->on[t] += r->s[hm[3 * t + q]]; if (r->on[t] == hsz[t]) r->full++; }
}
static void rcopy(Rep *d, const Rep *s) { memcpy(d->s, s->s, nv); memcpy(d->on, s->on, sizeof(int) * nh); d->full = s->full; d->obj = s->obj; }
static double energy(const Rep *r) { return -r->obj + J * r->full; }
static inline void setv(Rep *r, int v, int val) {
  if (r->s[v] == val) return;
  r->s[v] = val; int d = val ? 1 : -1;
  r->obj += (val ? 1 : -1) * h[v];
  for (int p = incs[v]; p < incs[v + 1]; p++) { int t = inc[p];
    if (r->on[t] == hsz[t]) r->full--;
    r->on[t] += d;
    if (r->on[t] == hsz[t]) r->full++;
  }
}
static int *cands, ncand; static int *bl; /* candidate ids; blocker scratch */
/* exchange p-bit: pick an off candidate v; B = for each hyperedge that blocks v, its cheapest
   other member; propose s_v = 1 and s_B = 0 together, accepted by the p-bit rule
   m = sgn(tanh(beta * I) - r) with I = (h_v - sum_B h) / 2. Turning words off never adds a
   penalty, so the proposed state has no new full hyperedge through v. */
static void exch(Rep *r, double beta) {
  if (!ncand) return;
  int v = cands[(int)(urand() * ncand)];
  if (r->s[v]) return;
  int nb = 0; double cost = 0;
  for (int p = incs[v]; p < incs[v + 1]; p++) { int t = inc[p];
    if (r->on[t] != hsz[t] - 1) continue;
    int bv = -1; double bh = 1e300;
    for (int q = 0; q < hsz[t]; q++) { int u = hm[3 * t + q]; if (u != v && r->s[u] && h[u] < bh) { bh = h[u]; bv = u; } }
    int seen = 0; for (int k = 0; k < nb; k++) if (bl[k] == bv) seen = 1;
    if (!seen) { bl[nb++] = bv; cost += bh; }
  }
  double x = beta * (h[v] - cost) / 2, th = tanh(x);
  if (th - (2 * urand() - 1) > 0) { for (int k = 0; k < nb; k++) setv(r, bl[k], 0); setv(r, v, 1); }
}
static void sweep(Rep *r, double beta) {
  for (int it = 0; it < ncand; it++) exch(r, beta);
  for (int it = 0; it < nv; it++) {
    int v = (int)(urand() * nv);
    int blocked = 0;
    for (int p = incs[v]; p < incs[v + 1]; p++) { int t = inc[p]; if (r->on[t] - r->s[v] == hsz[t] - 1) blocked++; }
    double field = h[v] - J * blocked;
    double x = beta * field, pr = x > 40 ? 1 : x < -40 ? 0 : 1 / (1 + exp(-x));
    setv(r, v, urand() < pr);
  }
}
static double best = 0; static unsigned char *bests;
static void track(const Rep *r) { if (r->full == 0 && r->obj > best + 1e-9) { best = r->obj; memcpy(bests, r->s, nv); } }
/* repair: greedily switch off the cheapest member of each full hyperedge, then try greedy adds */
static void repair(Rep *r) {
  for (int t = 0; t < nh; t++) if (r->on[t] == hsz[t]) {
    int bv = -1; double bh = 1e300;
    for (int q = 0; q < hsz[t]; q++) { int v = hm[3 * t + q]; if (h[v] < bh) { bh = h[v]; bv = v; } }
    setv(r, bv, 0);
  }
  for (int v = 0; v < nv; v++) if (!r->s[v]) {
    int ok = 1; for (int p = incs[v]; p < incs[v + 1] && ok; p++) { int t = inc[p]; if (r->on[t] == hsz[t] - 1) ok = 0; }
    if (ok) setv(r, v, 1);
  }
}
int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: pbit49 VARS HYP SENS MODE SEED SWEEPS [OUT]\n"); return 2; }
  double sens[16][16] = {{0}};
  FILE *f = fopen(argv[3], "r"); int i, a; double val;
  while (fscanf(f, "%d %d %lf", &i, &a, &val) == 3) sens[i][a] = val;
  fclose(f);
  f = fopen(argv[1], "r"); int cap = 1 << 15; vi = malloc(4 * cap); va = malloc(4 * cap); vx = malloc(4 * cap); vc = malloc(4 * cap);
  int id, x, c;
  while (fscanf(f, "%d %d %d %d %d", &id, &i, &a, &x, &c) == 5) {
    if (nv == cap) { cap *= 2; vi = realloc(vi, 4 * cap); va = realloc(va, 4 * cap); vx = realloc(vx, 4 * cap); vc = realloc(vc, 4 * cap); }
    if (id != nv) { fprintf(stderr, "ids not consecutive\n"); return 1; }
    vi[nv] = i; va[nv] = a; vx[nv] = x; vc[nv] = c; nv++; }
  fclose(f);
  h = malloc(sizeof(double) * nv);
  for (int v = 0; v < nv; v++) h[v] = sens[vi[v]][va[v]] * 1e12;
  f = fopen(argv[2], "r"); int hcap = 1 << 16; hsz = malloc(4 * hcap); hm = malloc(12 * hcap);
  char line[128];
  while (fgets(line, sizeof line, f)) {
    int p[3], k = sscanf(line, "%d %d %d", &p[0], &p[1], &p[2]);
    if (k < 2) continue;
    if (nh == hcap) { hcap *= 2; hsz = realloc(hsz, 4 * hcap); hm = realloc(hm, 12 * hcap); }
    hsz[nh] = k; for (int q = 0; q < 3; q++) hm[3 * nh + q] = q < k ? p[q] : -1; nh++; }
  fclose(f);
  incs = calloc(nv + 1, sizeof(int));
  for (int t = 0; t < nh; t++) for (int q = 0; q < hsz[t]; q++) incs[hm[3 * t + q] + 1]++;
  for (int v = 0; v < nv; v++) incs[v + 1] += incs[v];
  inc = malloc(sizeof(int) * incs[nv]); int *fill = calloc((size_t)(nv > 0 ? nv : 1), sizeof(int));
  for (int t = 0; t < nh; t++) for (int q = 0; q < hsz[t]; q++) { int v = hm[3 * t + q]; inc[incs[v] + fill[v]++] = t; }
  cands = malloc(sizeof(int) * nv); bl = malloc(sizeof(int) * (nv + 1));
  for (int v = 0; v < nv; v++) if (vc[v] && incs[v + 1] > incs[v]) cands[ncand++] = v;
  double hmax = 0, hmin = 1e300;
  for (int v = 0; v < nv; v++) if (incs[v + 1] > incs[v]) { if (h[v] > hmax) hmax = h[v]; if (h[v] < hmin && h[v] > 0) hmin = h[v]; }
  J = 4 * hmax;
  rs = 0x9E3779B97F4A7C15ull ^ (uint64_t)atoll(argv[5]) * 0xD1B54A32D192ED03ull; if (!rs) rs = 1;
  long sweeps = atol(argv[6]);
  bests = malloc(nv);
  for (int v = 0; v < nv; v++) bests[v] = !vc[v];
  fprintf(stderr, "%d variables, %d hyperedges, h in [%.3g, %.3g] (1e-12 units), J %.3g\n", nv, nh, hmin, hmax, J);
  if (!strcmp(argv[4], "pt")) {
    int R = 32; Rep *rep = malloc(sizeof(Rep) * R); double *beta = malloc(sizeof(double) * R);
    double *hc = malloc(sizeof(double) * nv); int nc = 0;
    for (int v = 0; v < nv; v++) if (vc[v]) hc[nc++] = h[v];
    double med = 1; if (nc) { for (int p = 1; p < nc; p++) { double t = hc[p]; int q = p - 1; while (q >= 0 && hc[q] > t) { hc[q + 1] = hc[q]; q--; } hc[q + 1] = t; } med = hc[nc / 2]; }
    double bmin = 0.3 / med, bmax = 30 / hmin;
    fprintf(stderr, "parallel tempering: %d replicas, beta %.3g -> %.3g\n", R, bmin, bmax);
    for (int k = 0; k < R; k++) { beta[k] = bmin * pow(bmax / bmin, (double)k / (R - 1)); rinit(&rep[k]); }
    track(&rep[0]);
    long acc = 0, tries = 0;
    for (long s = 0; s < sweeps; s++) {
      for (int k = 0; k < R; k++) { sweep(&rep[k], beta[k]); track(&rep[k]); }
      for (int k = (s & 1); k + 1 < R; k += 2) {
        double d = (beta[k + 1] - beta[k]) * (energy(&rep[k + 1]) - energy(&rep[k]));
        tries++;
        if (d >= 0 || urand() < exp(d)) { Rep t = rep[k]; rep[k] = rep[k + 1]; rep[k + 1] = t; acc++; }
      }
      if (s % 50 == 49) { for (int k = R - 4; k < R; k++) { Rep t; rinit(&t); rcopy(&t, &rep[k]); repair(&t); track(&t); free(t.s); free(t.on); } }
      if (s % 200 == 199) fprintf(stderr, "sweep %ld best %.6g swap-rate %.2f\n", s + 1, best, (double)acc / tries);
    }
  } else {
    int P = 256; Rep *pop = malloc(sizeof(Rep) * P), *nxt = malloc(sizeof(Rep) * P);
    for (int k = 0; k < P; k++) { rinit(&pop[k]); rinit(&nxt[k]); }
    /* start where candidate words are free but the valuable existing words stay frozen:
       beta_min = 1 / median candidate value */
    double *hc = malloc(sizeof(double) * nv); int nc = 0;
    for (int v = 0; v < nv; v++) if (vc[v]) hc[nc++] = h[v];
    double med = 1; if (nc) { for (int p = 1; p < nc; p++) { double t = hc[p]; int q = p - 1; while (q >= 0 && hc[q] > t) { hc[q + 1] = hc[q]; q--; } hc[q + 1] = t; } med = hc[nc / 2]; }
    double bmin = 1 / med, bmax = 30 / hmin; int steps = (int)sweeps; double *wt = malloc(sizeof(double) * P);
    fprintf(stderr, "population annealing: beta %.3g -> %.3g\n", bmin, bmax);
    double bprev = bmin;
    for (int st = 0; st < steps; st++) {
      double b = bmin * pow(bmax / bmin, (double)st / (steps - 1));
      double emin = 1e300; for (int k = 0; k < P; k++) if (energy(&pop[k]) < emin) emin = energy(&pop[k]);
      double W = 0; for (int k = 0; k < P; k++) { wt[k] = exp(-(b - bprev) * (energy(&pop[k]) - emin)); W += wt[k]; }
      /* systematic resampling */
      double u0 = urand() * W / P, acc = 0; int k = 0;
      for (int m = 0; m < P; m++) { double target = u0 + m * W / P; while (acc + wt[k] < target && k < P - 1) { acc += wt[k]; k++; } rcopy(&nxt[m], &pop[k]); }
      Rep *t = pop; pop = nxt; nxt = t;
      for (int m = 0; m < P; m++) { sweep(&pop[m], b); sweep(&pop[m], b); track(&pop[m]); }
      bprev = b;
      if (st % 20 == 19) fprintf(stderr, "step %d beta %.3g best %.6g\n", st + 1, b, best);
    }
    for (int m = 0; m < P; m++) { repair(&pop[m]); track(&pop[m]); }
  }
  int add = 0, rem = 0; double ga = 0, gr = 0;
  FILE *fo = argc > 7 ? fopen(argv[7], "w") : NULL;
  for (int v = 0; v < nv; v++) {
    if (vc[v] && bests[v]) { add++; ga += h[v]; if (fo) fprintf(fo, "+ %d %d %d\n", vi[v], va[v], vx[v]); }
    if (!vc[v] && !bests[v]) { rem++; gr += h[v]; if (fo) fprintf(fo, "- %d %d %d\n", vi[v], va[v], vx[v]); }
  }
  if (fo) fclose(fo);
  printf("%s seed %s: best first-order gain %.6g e-12 (added %d worth %.6g, removed %d worth %.6g)\n", argv[4], argv[5], best, add, ga, rem, gr);
  return 0;
}
