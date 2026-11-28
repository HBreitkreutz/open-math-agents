# Three finite cases of the mixed van der Waerden conjecture

Let $r_k(N)$ be the largest size of a subset of the integers from 1 to $N$ that contains no $k$-term arithmetic progression of positive difference. The mixed number $w_2(k;k)$ is the first interval length for which $k-1$ deleted points cannot meet every such progression. These certificates verify three cases of Maran, Reddy, Sharma and Tripathi's Conjecture 4.1. [Original paper, §4](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

| Prime $p$ | $k=p+2$ | $w_2(k;k)=N$ | $r_k(N-1)=r_k(N)$ | Propagation steps |
|---:|---:|---:|---:|---:|
| 13 | 15 | 185 | 170 | 206,738 |
| 19 | 21 | 383 | 362 | 676,477 |
| 23 | 25 | 555 | 530 | 2,090,533 |

## Constructions

Put $N=p(p+1)+3$. In the interval ending at $N-1$, delete $jp+1$ for $1\le j\le p$, and also delete $N-1$. At length $N$, add $N$ to those deletions. The verifier checks every progression directly.

Every difference below $p$ is invertible modulo $p$, so each progression meets residue 1. The only residue-1 points outside the selected interior are 1 and $N-2$. A progression containing 1 also contains $1+pd$. If it contains $N-2$ at index $p$ or later, it also contains $N-2-pd$. For $d=1$ at length $N$, the last progression can instead meet $N-1$ or $N$. The progressions of difference $p$ start at 1, 2 or 3 and meet respectively $p+1$, $N-1$ or $N$. This gives $p+1$ deletions at $N-1$ and $p+2$ at $N$.

## Upper bounds

The certificate for each $N$ rules out a set of at most $b=p+1$ deleted points meeting every progression. This rules out at most $p$ deletions at $N-1$ as well, since adding the new endpoint would produce a forbidden cover at $N$. The constructions give equality at both lengths.

A Boolean variable at each position says whether it is deleted. Every progression contributes a clause requiring at least one deletion. For each difference $d$, partition the interval into residue classes. A class of length $L$ needs at least $\lfloor L/k\rfloor$ deletions by its disjoint blocks of length $k$. After reserving these minima in the other classes, the remaining budget gives a cap for this class. In its prefix of length $i$, the count lies between $\lfloor i/k\rfloor$ and the smaller of $i$ and the cap minus $\lfloor(L-i)/k\rfloor$. Threshold variables represent that prefix count. Four implications express that advancing one position adds its deletion indicator. Between two prefixes a distance $tk$ apart the count must rise by at least $t$. Every hypothetical cover extends to a satisfying assignment by using its actual prefix counts. The residue-class count method was previously used for the separate prime-length conjecture. [Prior finite work for Conjecture 4.2](https://github.com/Deldor14/open-math-agents/tree/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases)

## Reproduction

Run `python verify.py` in this directory. Python's standard library is sufficient. To check one case, run `python verify.py 13`. The program reconstructs the clauses, checks the explicit witnesses, and derives the empty clause from the compressed positive LRAT hints. Each derived clause is checked by assuming it false and following unit clauses until a contradiction. The files omit deletion records, which are unnecessary for these addition-only proofs. CaDiCaL 1.9.5 generated the original DRAT proofs. A separate run of drat-trim verified each proof in RUP-only mode and produced the hints. [Pinned independent verifier](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)
