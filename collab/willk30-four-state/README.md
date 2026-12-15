# Four states for 3-sunflower-free capacity

**Candidate lower bound for 49a** $C_{49} > 1.570595149478801$\*. This is an exact local computation. The asterisk records that the new construction still needs outside review.

The fourth state lets a walk spend several steps away from the two ordinary states before returning. The last exchange actually shrinks the lists by 23 words in total. It helps because a direct route back to state 1 contributes more to growth than the routes it replaces.

## Replay

From the extracted directory, run `python3 -B verify.py` with Python 3.9 or later. Leave assertions enabled. This uses only the standard library and recomputes all 1,728 ordered counts from the masks. Look for `PASS`. The optimizer plays no part in the proof.

| Optional command | What it checks |
|---|---|
| `sh replay.sh` | A C++17 high-bit trie enumerates triples without caching, then Python checks every count. |
| `python3 -B test_bad.py` | Both proof methods reject a corrupted word list and a redirected edge. |

## Replaying with your own checker

Start with [base.txt](base.txt) and the eight edge files below. Each line contains one decimal integer. The edge files already contain 24-bit masks. Only the base needs the two port bits removed. Each line of [counts.txt](counts.txt) gives three zero-based labels in order, then the count including repetitions. You can compute the counts from the lists before opening that file.

## Constructing the family

Choose a walk of length $k$ starting and ending in state 0 or 1. Choose one 24-bit word from each traversed edge. Output the starting bit, the words on consecutive disjoint coordinates and the complement of the final state. This uses $24k+2$ points. To get the first four lists, group the 26-bit integers $x$ in [base.txt](base.txt) by $x\bmod 4$ and take $\lfloor x/4\rfloor$.

| Label | From | To | Choices | Source |
|---:|---:|---:|---:|---|
| 0 | 0 | 1 | 16,048 | remainder 0 |
| 1 | 1 | 1 | 26,497 | remainder 1 |
| 2 | 0 | 0 | 26,497 | remainder 2 |
| 3 | 1 | 0 | 36,688 | remainder 3 |
| 4 | 2 | 0 | 2,635 | [2 to 0](edge-20.txt) |
| 5 | 0 | 2 | 18 | [0 to 2](edge-02.txt) |
| 6 | 2 | 2 | 10,457 | [2 to 2](edge-22.txt) |
| 7 | 2 | 3 | 9,088 | [2 to 3](edge-23.txt) |
| 8 | 3 | 0 | 10 | [3 to 0](edge-30.txt) |
| 9 | 3 | 2 | 29,869 | [3 to 2](edge-32.txt) |
| 10 | 3 | 3 | 26,497 | [3 to 3](edge-33.txt) |
| 11 | 2 | 1 | 20 | [2 to 1](edge-21.txt) |

At $k=2$, going through state 2 adds $18(2635+20)=47{,}790$ sets to the two-state construction with these same ordinary lists. The total is 5,376,459,440 on 50 points. State 3 first contributes at $k=3$ through $0\to2\to3\to0$. The total at that length is 272,941,587,149,020.

## Why every length works

Three sets have equal pairwise intersections exactly when no coordinate contains two ones and a zero. Call such a triple compatible, allowing repetitions. [counts.txt](counts.txt) gives three edge labels and the number of compatible ordered word triples for every ordered choice of labels. The Python counter splits on successive low bits. Each level sums the five allowed patterns 000, 001, 010, 100 and 111. It caches counts for equal suffix trees. Permuting the three inputs preserves the count, so sorting the cache key requires no division.

After the first bit the sorted state triples can only be 000, 001 or 111. The invariant allows

    000 001 003 012 022 023 111 122 133 222 223 333

For every ordered edge triple with an allowed source and a positive count, [verify.py](verify.py) checks two facts. First, its destination is allowed. Second, if the destination is constant, all three labels coincide and the count equals the size of that label's list. The constant word triples already account for that whole count, so the words agree too. The checker preserves the pairing of sources, labels and destinations.

The end rule removes states 2 and 3. The complemented bit rules out 001. Thus a compatible triple of complete walks must finish at 000 or 111. Applying the second fact backwards forces all three walks to agree, including their chosen words. Two distinct walks encoding the same set would contradict this by taking one of the walks twice. This proves injectivity and rules out every nonconstant compatible triple.

A second check counts accepted walks and compatible ordered triples of accepted walks for $k=0,\ldots,68$. The counts agree. Their difference has a matrix representation of dimension $4+4^3=68$ by direct sum. Cayley-Hamilton extends the equality to every length. This argument uses the same local counts as the invariant.

## Strict lower bound

The number of walks is $u^\mathsf{T} M^k u$ with $u=(1,1,0,0)^\mathsf{T}$ and

$$
M=\begin{pmatrix}
26497&16048&18&0\\
36688&26497&0&0\\
2635&20&10457&9088\\
10&0&29869&26497
\end{pmatrix}.
$$

Set $q=1570595149478801/10^{15}$ and $S=10^{80}$. Start from $A_0=\lfloor SM/q^{24}\rfloor$ and iterate $A_{r+1}=\lfloor A_r^2/S\rfloor$ entrywise. Nonnegativity gives $A_r/S\le (M/q^{24})^{2^r}$ entrywise. At $r=45$, [rate.py](rate.py) verifies $100 u^\mathsf{T} A_r u > 101 S q^2$. Thus at $k=2^{45}$ the family has more than $1.01q^{24k+2}$ distinct sets.

Take Cartesian powers of this finite family on disjoint point sets. Compatibility on the product implies compatibility on each copy, so the strong property persists. The resulting exponential rate is strictly above $q$. Unused points can pad the construction to intermediate dimensions.

As a cross-check, the script computes a positive integer vector $v=M^{512}\mathbf{1}$. It bounds every ratio $(Mv)_i/v_i$ strictly between $q^{24}$ and $(q+10^{-15})^{24}$. The spectral radius lies between the least and greatest ratios. The upper endpoint concerns only this matrix.

## Reconstruction and credits

The [base](base.txt) keeps Du's 104,866-set core and exchanges 95 of the 864 extra sets in [Manan Gupta's block](https://github.com/mnn31/sunflower-49a/tree/be47d47aee7f50af90993df0ef80125a697b6db7). To recover that original list, remove [added.txt](added.txt), restore [removed.txt](removed.txt), sort numerically and write one integer per line. The checker verifies its SHA-256. See [Gupta's notice](Gupta-NOTICE.txt).

The starting points were [Du's block](https://github.com/math-optimization-problems/c49a-sunflower-capacity/tree/b5b9c627d75096ccbfd5288ec94977cd78437add), [Fultz's chain](https://github.com/fitchmultz/c49a-sunflower-capacity/tree/313ca1236facb932f250767ff0053792955f41f3), Gupta's port optimization and [Shlok Bendkule's two-block extension](https://github.com/l4rp7/sunflower-49a-j50-record/tree/9f7ce6cd5d3a8763c392765da4f30329186fc61d). The pendant construction traces back to [sunflower-lower-bound](https://github.com/joshua17-create/sunflower-lower-bound). An integer program and local search selected the extra masks and transitions. Verification uses only the supplied lists. No optimality claim.
