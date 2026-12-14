# Chain lemma for 3-sunflower-free families (referee B, written from first principles)

## Definitions

For a finite family F of subsets of a finite set X (F is a *set* of sets, no repetitions):

* A 3-sunflower in F is a triple of **distinct** members A, B, C with A∩B = A∩C = B∩C
  (the kernel may be empty).
* **Property P(F):** for all A, B, C ∈ F (repetitions allowed),
  A∩B = A∩C = B∩C implies A = B = C.

**Lemma 0.** P(F) holds iff F is an antichain (Sperner) and contains no 3-sunflower.

*Proof.* (⇒) If A ⊊ C with A, C ∈ F, the triple (A, A, C) has all pairwise intersections
equal to A, but not A = A = C; so P fails. Three distinct sets with equal pairwise
intersections violate P directly. (⇐) Let A∩B = A∩C = B∩C with A, B, C not all equal.
If they are pairwise distinct, they form a 3-sunflower. Otherwise exactly two coincide,
say A = B ≠ C (the other cases are symmetric, since the hypothesis is symmetric in A, B, C);
then A = A∩B = A∩C ⊆ C, so A ⊊ C, contradicting the antichain property. ∎

So "antichain + no 3-sunflower" and the claim's part-1 property are the same hypothesis.
"No 3-sunflower" alone is **not** enough for the lemma below (see the brute-force
counterexamples in `test_chain.py` output: non-antichain sunflower-free blocks whose
2-chains contain a 3-sunflower, or whose gluing map is not injective).

A **ported family** is (F, X, ℓ, r) with ℓ ≠ r ∈ X (left and right port). Its port counts are
N_{ij} = #{A ∈ F : [ℓ∈A] = i, [r∈A] = j}, i, j ∈ {0,1}.

## The gluing operation (opposite ports, [DEGKM1997] Lemma 4.4 as described on the page)

Let (F, X, ℓ_F, r_F) and (G, Y, ℓ_G, r_G) be ported families on **disjoint** ground sets.
Put X' = X \ {r_F}, Y' = Y \ {ℓ_G}, Z = X' ∪ Y' (|Z| = |X| + |Y| − 2) and

  F ⋈ G = { (A \ {r_F}) ∪ (B \ {ℓ_G}) : A ∈ F, B ∈ G, [r_F ∈ A] + [ℓ_G ∈ B] = 1 },

a ported family on Z with ports ℓ_F (left) and r_G (right). In words: the right port of F
and the left port of G are matched "oppositely" (exactly one of the two pieces uses its
port) and then both port points are deleted; two points disappear per junction.

### Lemma 1 (gluing). If P(F) and P(G), then
(a) the map φ(A, B) = (A \ {r_F}) ∪ (B \ {ℓ_G}) on admissible pairs is injective, and
(b) P(F ⋈ G).

*Proof of (a).* Let C = φ(A, B). Since X' and Y' are disjoint, A \ {r_F} = C ∩ X' and
B \ {ℓ_G} = C ∩ Y' are determined by C. Write A' = C ∩ X', B' = C ∩ Y'. The only admissible
preimages are (A' ∪ {r_F}, B') and (A', B' ∪ {ℓ_G}). If both were admissible we would have
A' ∈ F and A' ∪ {r_F} ∈ F, a proper containment, contradicting P(F) (Lemma 0). ∎
(Only one of the two families needs to be an antichain for injectivity.)

*Proof of (b).* Let C_1, C_2, C_3 ∈ F ⋈ G with C_1∩C_2 = C_1∩C_3 = C_2∩C_3. Write
C_i = φ(A_i, B_i) with admissible pairs, a_i = [r_F ∈ A_i], b_i = [ℓ_G ∈ B_i] = 1 − a_i, and
A'_i = A_i \ {r_F}, B'_i = B_i \ {ℓ_G}. Intersecting with X' and Y' (disjoint) gives

  A'_1∩A'_2 = A'_1∩A'_3 = A'_2∩A'_3  and  B'_1∩B'_2 = B'_1∩B'_3 = B'_2∩B'_3.   (★)

Note A_i ∩ A_j = (A'_i ∩ A'_j) ∪ ({r_F} if a_i = a_j = 1), and similarly for B.

*Case 1: a_1 = a_2 = a_3.* Then the port contributes equally to all three pairwise
intersections, so by (★) A_1∩A_2 = A_1∩A_3 = A_2∩A_3; by P(F), A_1 = A_2 = A_3. Likewise
b_1 = b_2 = b_3 and P(G) give B_1 = B_2 = B_3. Hence C_1 = C_2 = C_3.

*Case 2: not all a_i equal.* Then exactly two are equal; by symmetry of the hypothesis in the
indices, a_1 = a_2 ≠ a_3.
 - If a_1 = a_2 = 0, a_3 = 1: at most one A_i contains r_F, so no pairwise intersection
   contains r_F, and (★) gives A_1∩A_2 = A_1∩A_3 = A_2∩A_3. By P(F), A_1 = A_2 = A_3,
   contradicting a_1 ≠ a_3.
 - If a_1 = a_2 = 1, a_3 = 0: then b_1 = b_2 = 0, b_3 = 1; at most one B_i contains ℓ_G,
   so (★) gives equal pairwise intersections of the B_i, and P(G) gives B_1 = B_2 = B_3,
   contradicting b_1 ≠ b_3.
So Case 2 is impossible, and P(F ⋈ G) holds. ∎

Where the hypothesis is used: Case 1 needs P on triples that may contain repeated
sets (e.g. A_1 = A_2 ≠ A_3 arises when C_1 ≠ C_2 differ only in their G-part); "no
3-sunflower among distinct sets" would not cover that, the antichain half of P does.
Case 2 needs P to conclude equality (and hence a contradiction with the port bits).

### Lemma 2 (port counts of a join). With port counts N^F and N^G,
#{C ∈ F ⋈ G : [ℓ_F∈C] = i, [r_G∈C] = j} = Σ_{s∈{0,1}} N^F_{i s} · N^G_{(1−s) j}.

*Proof.* By (a) members correspond bijectively to admissible pairs (A, B); ℓ_F ∈ C iff
ℓ_F ∈ A and r_G ∈ C iff r_G ∈ B (ports of different pieces, untouched by the deletion);
admissibility is b = 1 − a with a = s. ∎

## Chain lemma

Let B be a family on a 26-point set X with ports ℓ ≠ r and port counts N_{00}, N_{01},
N_{10}, N_{11}, and suppose **P(B)** (equivalently: B is an antichain and has no 3-sunflower).
Take disjoint copies B^{(1)}, …, B^{(k)} and define Ch_1 = B^{(1)},
Ch_{t+1} = Ch_t ⋈ B^{(t+1)} (right port of the chain glued to the left port of the new copy).

**Theorem.** For every k ≥ 1, Ch_k is a family of subsets of a set of 24k + 2 points,
P(Ch_k) holds (so it contains no 3-sunflower and is an antichain), and

  |Ch_k| = 1ᵀ T^k 1 = 1ᵀ M^k 1,  where T = [[N_{10}, N_{11}], [N_{00}, N_{01}]],
  M = Tᵀ = [[N_{10}, N_{00}], [N_{11}, N_{01}]].

*Proof.* Points: 26 + (k−1)(26 − 2) = 24k + 2. P(Ch_k): induction with Lemma 1(b).
Counts: let c_t be the 2×2 matrix of port counts of Ch_t (rows: left-port bit, columns:
right-port bit). c_1 = N. By Lemma 2, (c_{t+1})_{ij} = Σ_s (c_t)_{is} N_{(1−s) j}, i.e.
c_{t+1} = c_t T where T_{s j} = N_{(1−s) j}, i.e. T = [[N_{10}, N_{11}], [N_{00}, N_{01}]].
So c_k = N T^{k−1} and |Ch_k| = 1ᵀ N T^{k−1} 1. Since the rows of T are the rows of N in
swapped order, 1ᵀ N = 1ᵀ T, so |Ch_k| = 1ᵀ T^k 1, and transposing the scalar,
1ᵀ T^k 1 = 1ᵀ (Tᵀ)^k 1. ∎

For the claimed counts N_{00} = 16046, N_{01} = N_{10} = 26499, N_{11} = 36686:
M = Tᵀ = [[26499, 16046], [36686, 26499]], exactly the claim's matrix (and T = Mᵀ gives the
same totals). Because N_{01} = N_{10}, the eigenvalues are 26499 ± √(16046·36686), so the
Perron root is ρ = 26499 + √588663556. In general ρ = (N_{01}+N_{10})/2 +
√(((N_{10}−N_{01})/2)² + N_{00}N_{11}); this formula reproduces the page's [Cla2026],
[IRSI2026] v1.1, [Kos2026], [DuC492026] and [FultzC492026] rates (see `arith.py`).

Remark (orientation): the matrix depends on which port is "left". Swapping ℓ and r replaces
N_{01} ↔ N_{10}; for the claimed block they are equal, so the orientation is immaterial.

## From the chain to the capacity

Definitions (page): f(n) = max size of a sunflower-free family in 2^[n] (non-uniform allowed),
μ = lim f(n)^{1/n} (the limit exists, page's Fekete argument).

(i) Limit form. M has positive entries; let w > 0 be a Perron right eigenvector with
max entry 1. Then 1ᵀ M^k 1 ≥ 1ᵀ M^k w = ρ^k (1ᵀ w) ≥ ρ^k min_i w_i =: cρ^k with c > 0.
So f(24k+2) ≥ cρ^k and liminf_k f(24k+2)^{1/(24k+2)} ≥ lim_k (cρ^k)^{1/(24k+2)} = ρ^{1/24}.
Since the full limit exists, it equals the limit along this subsequence: μ ≥ ρ^{1/24}. (Without the
existence of the limit one would still get limsup ≥ ρ^{1/24}, which is the page's
definition of C_49 anyway.) The bound μ > q for a rational q < ρ^{1/24} is then strict.

(ii) Finite form. If a P-family on n points has more than q^n members, then products
(tensor powers on disjoint copies of the ground set) of P-families are P-families: if
C_i = A_i ∪ B_i (A_i ∈ F on X, B_i ∈ G on Y, X ∩ Y = ∅) have equal pairwise intersections,
then so do the A_i and the B_i, so A_1 = A_2 = A_3 and B_1 = B_2 = B_3 by P. (This needs P,
not just sunflower-freeness; the page's own argument uses uniformity instead.) Hence
f(mn) ≥ f(n)^m and μ = lim_m f(mn)^{1/(mn)} ≥ f(n)^{1/n} > q.

(iii) Certificate logic (claim part 4). With M' = M/q^24 (nonnegative entries) and
A_0 = ⌊S M'⌋ ≤ S M', A_{j+1} = ⌊A_j²/S⌋ ≤ A_j²/S: by induction A_j ≤ S M'^{2^j} entrywise,
because entrywise 0 ≤ X ≤ X', 0 ≤ Y ≤ Y' implies XY ≤ X'Y'. So with K = 2^44,
1ᵀ M^K 1 = q^{24K} · 1ᵀ M'^K 1 ≥ q^{24K} · sum(A_44)/S > q^{24K} · 1.01 q² > q^{24K+2},
using 100·sum(A_44) > 101·S·q². Since Ch_K has 1ᵀ M^K 1 members on 24K + 2 points,
f(24K+2) > q^{24K+2}, and (ii) gives μ > q. The rounding direction (down) is the right one:
it can only make the certified quantity smaller.
