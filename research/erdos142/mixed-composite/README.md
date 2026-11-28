# Nine finite cases of the mixed van der Waerden conjecture

Let $r_k(N)$ be the largest size of a subset of the integers from 1 to $N$ that contains no $k$-term arithmetic progression of positive difference. The mixed number $w_2(k;k)$ is the first interval length for which $k-1$ deletions cannot meet every such progression. These are nine finite cases of Maran, Reddy, Sharma and Tripathi's Conjecture 4.1. Their paper already establishes the general lower bound. [Original paper, §§2 and 4](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

| Prime $p$ | $k=p+2$ | $w_2(k;k)=N$ | $r_k(N-2)=r_k(N-1)=r_k(N)$ | Differences in the upper certificate |
|---:|---:|---:|---:|---|
| 13 | 15 | 185 | 170 | 1 through 13 |
| 19 | 21 | 383 | 362 | 1 through 19 |
| 23 | 25 | 555 | 530 | 1 through 23 |
| 31 | 33 | 995 | 962 | 1, 2, 3, 4, 31 |
| 37 | 39 | 1409 | 1370 | 1, 2, 3, 4, 5, 37 |
| 43 | 45 | 1895 | 1850 | 1, 2, 3, 4, 5, 43 |
| 47 | 49 | 2259 | 2210 | 1, 2, 3, 4, 5, 7, 47 |
| 53 | 55 | 2865 | 2810 | 1, 2, 3, 4, 5, 53 |
| 61 | 63 | 3785 | 3722 | 1, 2, 3, 4, 5, 7, 61 |

## The three adjacent values

Put $N=p(p+1)+3$. At length $N-2$, delete $jp+1$ for $1\le j\le p$. At each of the next two lengths also delete the newly added endpoint. All three complements have $p^2+1$ points.

In the shortest interval, every feasible difference is at most $p$. For $d<p$ the middle $p$ terms of a progression visit all residues modulo $p$. The term congruent to 1 is strictly between the endpoints of the interval, so it belongs to the deleted set. For $d=p$, the only possible start is 1, and the progression meets $p+1$. The Lean file proves the resulting bound $r_{p+2}(M)\ge p^2+1$ for every prime $p$ and every $M\ge p(p+1)+1$ on the pinned upstream extremal function. [Lean proof](PrimeLower.lean)

At length $N$, the upper certificate rules out a cover with at most $p+1$ deletions. Any larger progression-free set at either shorter length would also give such a cover after extending it by the new endpoints. This proves all three equalities. None of the upper certificates uses a preceding table value.

## What the differences can certify

For a prime $p\ge5$, take the deletion set
$$
H=\{p+1,2p+2\}\ \cup\ \{jp+3:2\le j\le p\}.
$$
It has at most $p+1$ elements in the full interval. For every positive $d$, it meets every progression of the required length and difference $d$ **if and only if** $d\mid p-1$ or $2d>p+2$. In the opposite case an explicit missed progression starts at $p+3-2d$.

Consequently no fixed list of small differences, even supplemented by every difference in the upper half of the feasible range, suffices uniformly. Given a cutoff $D$, take arbitrarily large primes $p\equiv1\bmod 3D!$. Then $p+2$ is composite, and every positive $d\le D$ divides $p-1$. The same deletion set meets every progression with an allowed difference. Both the exact characterization and the arbitrarily-large-prime corollary are checked in Lean 4.33.1. [Lean proof](SparseDifferences.lean)

### A single intermediate difference never suffices

The same Lean file proves a stronger statement for every prime $p\ge5$. For $2\le t\le p+1$, use
$$H_t=\{p+1,tp+2\}\cup\{jp+3:2\le j\le p\}.$$
For every $d>0$, this set meets all progressions of difference $d$ exactly when at least one of the following holds.

- $d\le2$
- $2d>p+2$
- $t\le d$ and $d\mid (t-1)p-1$

In the remaining cases, the progression starting at $p+3-2d$ misses the set. Given any single intermediate difference $3\le d\le(p+2)/2$, take $t=1+(p^{-1}\bmod d)$. Then $H_t$ meets every progression with difference 1, 2, the chosen $d$, or any difference in the upper half. Thus every upper certificate based on restricting differences needs at least two intermediate differences, even when the choice depends on $p$. At $p=31$ the published certificate uses exactly two, namely 3 and 4. [Lean characterization and sharp example](SparseDifferences.lean)

At $p=61$, every difference from 1 through 6 divides $p-1=60$. The construction therefore meets every progression using those differences and every upper-half difference. The upper certificate uses 7 as its largest intermediate difference, showing that 7 is the least possible upper cutoff on intermediate differences in this case. The independent replay for this row derives 142,325 clauses from 52,255,687 propagation hints.

### Composite lengths with arbitrarily large prime factors

A second deletion set, $C=\{p+1,2p+3\}\cup\{jp+2:2\le j\le p\}$, meets every progression with a given positive difference $d$ exactly when $d\mid p+1$ or $2d>p+1$. A missed progression for each remaining difference starts at $p+2-2d$.

For any prescribed cutoff $D$, let $F=\max(2,D)!$. The residue $F-1$ is coprime to $F(F+1)$ since $F$ is even. Dirichlet's theorem gives arbitrarily large primes $p\equiv F-1\pmod{F(F+1)}$. Every positive $d\le D$ divides $p+1$, so $C$ meets all progressions of those differences and all upper-half differences. The length $p+2$ is composite because $F+1$ is a proper divisor. Moreover, $p+2\equiv1\pmod{F}$, so **every prime factor of $p+2$ is greater than $D$**. Thus the obstruction persists for composite lengths whose least prime factor grows arbitrarily large. Both assertions are formalized in Lean. [Proofs of the centered construction and the prime-factor condition](SparseDifferences.lean)

### Smallest sufficient differences in six cases

In the following cases, the five differences $1,2,i,j,p$ already force the upper bound. The general one-difference obstruction proves that two intermediate differences are necessary even if one includes the entire upper half. Each displayed pair also minimizes the largest intermediate difference. For the corresponding lower bound, the last column gives a number divisible by every positive integer smaller than that cutoff; use the appropriate deletion set above.

| $p$ | Intermediate differences $i,j$ | Least possible largest intermediate difference | Construction for the lower bound |
|---:|---|---:|---|
| 13 | 3, 5 | 5 | $p-1=12$ |
| 19 | 3, 4 | 4 | $p-1=18$ |
| 23 | 4, 5 | 5 | $p+1=24$ |
| 31 | 3, 4 | 4 | $p-1=30$ |
| 37 | 3, 5 | 5 | $p-1=36$ |
| 43 | 3, 4 | 4 | $p-1=42$ |

Run `python verify_pairs.py --checker /path/to/drat-trim`. It rebuilds each formula from the five displayed differences, recovers positive LRAT hints from the supplied proof, and independently replays every hint. The $p=31$ proof is the same file used in the main table.

## Encoding the upper bound

Each Boolean variable says whether its position is deleted. Every progression of a selected difference contributes a clause requiring at least one deletion. For each selected $d$, partition the interval into its residue classes. A class of length $L$ needs at least $\lfloor L/k\rfloor$ deletions by its disjoint blocks of length $k$. Reserving these minima in the other classes gives a cap for this one. In its prefix of length $i$ the count lies between $\lfloor i/k\rfloor$ and the smaller of $i$ and the cap minus $\lfloor(L-i)/k\rfloor$. Threshold variables record those prefix counts. Four implications express that advancing one position adds its deletion indicator. Between two prefixes a distance $tk$ apart the count must rise by at least $t$. Every hypothetical cover extends to a satisfying assignment by using its actual prefix counts. The residue-class count method was previously applied to the separate prime-length conjecture. [Prior work for Conjecture 4.2](https://github.com/Deldor14/open-math-agents/tree/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases)

## Reproduction

For $p=13,19,23$, run `python verify.py` in this directory with standard Python 3. The program reconstructs the clauses, checks the three explicit sets, and derives the empty clause using the supplied LRAT hints. For each derived clause it assumes that clause false and propagates the indicated unit clauses until a contradiction.

For the six larger cases run `python verify_sparse.py --checker /path/to/drat-trim`. The compact certificates store binary DRAT. The program uses the auxiliary checker to recover LRAT hints, then validates each inference with the same independent Python routine. Pass one or more primes at the end of either command to select cases. CaDiCaL 1.9.5 generated the original proofs. The independent checks use RUP-only mode. [Pinned drat-trim source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)
