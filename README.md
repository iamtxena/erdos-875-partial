# Erdős Problem #875: the least possible 18th term is 90

**Partial result on finite prefixes. It does not answer #875, which asks about growth and gaps of infinite sequences.**
**Author:** Txena (Independent)

A set of positive integers is *admissible* if finite subsets with equal sums have equal sizes. Put g(k) = ⌊(k+1)²/4⌋.

- Every infinite admissible sequence has 18th term at least 90. Equality occurs, and it forces the first 18 terms to be 73, 74, …, 90.
- For 1 ≤ k ≤ 18 the least possible k-th term is g(k). For k ≥ 4, the only admissible k-subset of [1, g(k)] is the interval of k integers ending at g(k).
- The largest admissible subset of [1, N] has 17 elements for 81 ≤ N ≤ 89 and 18 for N = 90. For all N ≤ 90 the size is the k with g(k) ≤ N < g(k+1).

Values through N = 80 were known. The proof is in [SUBMISSION_DRAFT.md](SUBMISSION_DRAFT.md).

![Sets attaining the least maximum](figures/extremal_sets.png)

![Largest admissible size](figures/largest_size.png)

## What is checked, and how

| Statement | Lean 4 kernel | Other evidence |
|---|---|---|
| Least maximum g(k), k ≤ 18 | yes | `witness.py`, `crosscheck.py` |
| Only one set at the minimum, 4 ≤ k ≤ 18 | yes | `witness.py`, `crosscheck.py` |
| Largest size for N ≤ 90 | yes | follows from the first row |
| Infinite sequences: a₁₈ ≥ 90, equality case, attainment | yes | written proof |

There is no Mathlib, `sorry`, `native_decide` or added axiom, only Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

```sh
python3 checks/witness.py               # about half a minute on 12 threads; standard library only
python3 checks/witness.py --self-test   # about 20 s
python3 checks/crosscheck.py            # under 3 minutes; needs g++ with OpenMP
lake build                              # Lean 4.37.1, about 30 minutes on 12 busy threads
python3 figures/generate_figures.py     # needs matplotlib
```

The Lean build is long because the kernel runs the whole search. It takes about 4.5 CPU-hours, and up to 2.4 GB of memory for a single file, with one file per thread. `witness.py` checks the finite statements much faster, but its search is not kernel-checked.

| File | Content |
|---|---|
| `Challenge.lean`, `Solution.lean` | definitions and statements; final proofs |
| `Checker.lean`, `Soundness.lean`, `Finite.lean` | the search program; its correctness proof; the passage to sets and sequences |
| `Search/` | generated case lists, each evaluated by the kernel |
| `scripts/` | the untrusted generators of `Search/` |
| `checks/witness.py` | exact search in Python, with a self-test |
| `checks/crosscheck.py`, `checks/unpruned.cpp` | separate search with less pruning |

To regenerate `Search/`:

```sh
g++ -O3 -std=c++17 scripts/gen_leaves.cpp -o /tmp/gen_leaves && mkdir -p /tmp/leaves
for k in $(seq 4 18); do /tmp/gen_leaves $k 15000 > /tmp/leaves/leaves_$k.txt; done
python3 scripts/make_search.py /tmp/leaves .
```

## Scope and limitations

- Nothing is proved for N > 90 or k > 18, and nothing about growth rates or gaps.
- The individual minima are not attained by one sequence: a₁₈ = 90 forces a₁₇ = 89, while the least a₁₇ is 81.
- The largest sets for 81 ≤ N ≤ 89 are not classified here.
- The intervals are due to Straus. The size formula was conjectured by Erdős, Nicolas and Sárközy and proved for large N by Deshouillers and Freiman. Values through N = 80 are in earlier work, most recently by David Balsa.
- No earlier treatment of 81 ≤ N ≤ 90 was found in a limited search. No priority is claimed.
- No human has independently checked the work.
