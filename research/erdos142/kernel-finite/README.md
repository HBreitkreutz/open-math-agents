# Finite 15-term arithmetic progression bound

Every set of integers meeting every 15-term arithmetic progression of positive common difference in `{1, …, 185}` has at least 15 elements. The same bound holds on `{0, …, 184}`. These are `Case13.upper_one_based` and `Case13.upper` in `Result13.lean`. Together with the explicit lower construction, this gives the exact maximum size 170 for a 15-term-progression-free subset of 185 consecutive integers. The parameter is the prime 13 in the finite cases of the mixed van der Waerden conjecture of Maran, Reddy, Sharma and Tripathi. [Original paper, Conjecture 4.1](https://doi.org/10.1216/RMJ-2018-48-3-885) [Lower construction](../mixed-composite/PrimeLower.lean)

The trace uses progressions of common differences 1, 2, 3, 5 and 13. For a hypothetical hitting set of size at most 14, `Model13.lean` proves the input clauses from prefix cardinalities and the progression hypotheses. The Python generator expands an LRAT refutation into ordinary Lean proof terms. It reconstructs the input clauses, emits the 2,297 input lemmas referenced by the trace, and proves 6,534 further lemmas using 216,835 unit or conflict hints. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for both final theorems.

## Reproduce

Use Python 3.10 or newer and Lean 4.33.1 with the dependencies of the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). With Mathlib built in that checkout, run the following command from its root. Replace the two paths with the location of these files and an empty build directory.

```sh
lake env python3 /path/to/kernel-finite/verify.py 13 --work /path/to/build
```

The verifier compiles every generated module, the counting model and the final two statements. The last lines print their axiom dependencies. The generator and compressed trace are inputs to proof reconstruction. The Lean kernel checks the resulting terms.

The project desk's general argument is credited to hrishikeshio. Jack Larmer formalized the cases for primes at least 53. [General Lean proof](https://github.com/jacklarmer/open-math-agents/blob/40d4a8e8e65c846183c0a505fed6aab41d66266c/research/erdos142/mrst-prime-plus-two.lean)
