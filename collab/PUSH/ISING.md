# An Ising machine on the 49a walk automaton

The search engine for this push is a p-bit sampler for a higher-order (3-body) Ising
Hamiltonian. Code: `collab/push49/` (`scan49.c`, `hyp49.c`, `pbit49.c`, `round49.sh`).

## 1. Spins

Fix the 10-state, 15-bit walk automaton (Du's states and words, Wright's extra words) and a
symmetric relation R of ordered state triples that contains the start triples and no
permutation of (0,1,1). The variables are:

- one p-bit s_v in {0,1} for every word already on an edge (start value 1);
- one p-bit for every candidate pair (edge i -> a, 15-bit word x) that the scan
  (`scan49.c`, FEW mode) finds blocked by at most 8 existing word pairs (start value 0).

In bipolar form m_v = 2 s_v - 1. Round 1 has 12,812 spins (3,257 existing words and 9,555
candidates).

## 2. Energy

Words u, v, w on edges (i,a), (j,b), (k,c) form a **bad column triple** when:

- (i,j,k) is in R;
- the three words are compatible: no bit position holds exactly two ones, i.e. none of the
  columns 110, 101, 011 occurs;
- and either (a,b,c) is not in R, or a = b = c without u = v = w.

Let H be the set of all such triples, as sets {u,v,w}. A set has 2 members when a word is
repeated, as in (x, x, z). `hyp49.c` enumerates every member of H that contains a candidate.
The Hamiltonian is

    E(s) = - sum_v h_v s_v  +  J * sum_{{u,v,w} in H3} s_u s_v s_w  +  J * sum_{{u,v} in H2} s_u s_v

- The 3-body terms are s_u s_v s_w over the triples in H3; H2 holds the 2-body terms.
- h_v > 0 is the value of keeping the word. Here that is the first-order Perron sensitivity
  of the rate to one more word on its edge, d(rho^(1/15)) / dM_ia, in units of 10^-12. With
  all h_v = 1, the first term is minus the number of words kept.
- J = 4 max h_v is the penalty lambda. It is larger than any single h_v, so a ground state
  never turns on a bad triple.

In spin variables s = (1 + m)/2, each 3-body term expands to
(1 + m_u + m_v + m_w + m_u m_v + m_u m_w + m_v m_w + m_u m_v m_w) / 8. So E is a cubic
polynomial in the m's: a third-order Ising Hamiltonian with fields, pair couplings and
3-spin couplings.

## 3. p-bit dynamics

Local field of spin v (half the energy change of flipping it on):

    I_v = ( h_v - J * #{ e in H containing v : every other member of e is on } ) / 2

The p-bit update is m_v = sgn( tanh(beta I_v) - r ), with r uniform on (-1, 1). Equivalently,
s_v = 1 with probability sigmoid(2 beta I_v). Spins are updated one at a time in random order
(asynchronous Gibbs sampling). One sweep is as many updates as there are spins.

- **Parallel tempering:** 24 replicas on a geometric ladder of beta from 0.1/max h to
  30/min h. Neighbouring replicas swap after every sweep with the Metropolis rule
  min(1, exp(dbeta dE)). Every 50 sweeps the 4 coldest replicas are copied and repaired:
  the cheapest member of any fully-on bad triple is switched off, then words are added
  greedily. The best zero-penalty state seen is kept.
- **Population annealing:** 256 replicas. beta is raised geometrically over the same range
  in SWEEPS steps. At each step the replicas are reweighted by exp(-dbeta E), resampled
  systematically, and given 2 Gibbs sweeps.

## 4. Why a zero-penalty state is a valid walk with a certified rate

A state with no fully-on member of H has no bad triple among its words. Existing words alone
have none: `hyp49.c` counts them and finds 0. Any bad triple containing a candidate is in H.
So the chosen word lists satisfy the layer condition for R:

- from every allowed source triple, compatible words lead to an allowed destination triple;
- equal destinations force equal sources and equal words.

R contains the start triples and excludes the end triple 011. By the Kirschenman / Du walk
lemma, the walks of length k then give a 3-sunflower-free family on 15k + 2 points whose size
is the upper-left 2 x 2 block sum of M^k. Here M_ia is the number of words on edge i -> a.

Every applied state is checked again by code that does not trust the sampler:

- recounting with `cnt49` and checking the layer condition with `rel49.py`;
- for the final automaton, two independent counters, an exact integer sub-eigenvector
  certificate for rho(M) and negative controls.

The sampler's objective is first order. The certified number is always the exact rate of
the final automaton.

Proofs and Lean formalization assisted with Claude (Anthropic).
