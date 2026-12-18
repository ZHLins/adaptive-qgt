# Feedback and the number of test batches

Helin Zhao · Beijing Starixs Technology Co., Ltd. · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Main paper](../paper/main.pdf) · [Proof companion](../paper/companion.pdf) · [Lean audit](../verification/formal-audit.md) · [中文导读](../docs/two-samples-zh.md)

A quantitative test returns the number of marks in a chosen subset. Tests in a batch are fixed before any of its answers arrive. A later batch can use all earlier answers. Every execution has a hard limit of $q$ tests.

The six research preprints below concern finer terms in the test budget. Unless otherwise specified, the input is a uniform set of $k$ marks, $k\to\infty$, $n\ge 2k$, with exact recovery, one guess and vanishing error. Permutation symmetry gives the corresponding randomized worst-input guarantee. The constructions allow exhaustive search.

## Where to start

For a concrete picture of feedback, start with the [even cycle](cycle-feedback.pdf). Its two alternating patterns give a single hidden bit that changes many counts together. The [three-batch proof](three-batch-threshold.pdf) explains how to align such changes across groups. With only two batches, one must prepare the first pools before learning which groups will be useful.

For $n=k^2$, read the [short-address construction](short-addresses.pdf) alongside [Section 5 of the two-sample converse](two-samples.pdf). One paper shows why distributing address coordinates across several possible occupancies helps. The other explains when changing just the second pools cannot improve the construction.

Each paper collects its verification notes in Appendix A. The covariance percentages, allocation table and sample coefficient comparisons are there for readers who want to check particular values. The proofs in the main text do not rely on those computations.

## Reading the bounds

Write $H=\log_2\binom nk$, $\ell=\log_2 k$, $g=\log_2\ell$ and $B=\log_2(n/k)$. A gain of $a g$ in the denominator $2H/q$ saves $(2a+o(1))Hg/\ell^2$ tests relative to $2H/\ell$. The symbol $a$ here measures a correction within the critical window. The first-order rate $c$ of the main paper equals 2 throughout that window.

| Regime | Achievable coefficient of $g$ | Upper bound |
|---|---:|---:|
| Three batches, any density | 1 | 1 |
| Two batches, any density | $1/3$ | 1 |
| Two batches, $1/2-k/n=O(1/\sqrt{\ell})$ | 1 | 1 |
| Two batches, $\liminf(\log_2\log_2 B)/g\ge1$ | 1 | 1 |
| Two batches, $n=k^2$ | $2/3$ | 1 |

The two-batch upper bound $\ell+g-\log_2 g+O(1)$ still permits coefficient one. The restricted $2/3$ converses use different hypotheses. One restricts the features read by the second batch. The other permits every second pool but requires the first answers to be close in conditional entropy to counts in sufficiently small blocks.

## Papers and evidence

Each PDF is paired with a standalone LaTeX source. The links to Lean, the dependency report, the finite program and its output refer to that paper only. The asymptotic proofs in all six papers are written mathematical arguments. None of the finite checks establishes a full asymptotic theorem.

### [The Second-Order Threshold for Adaptive Quantitative Group Testing](three-batch-threshold.pdf)

Three batches attain the second term for unrestricted feedback. Theorem 2 also determines the success exponent for lists on the scale $Hg/\ell$. Lean checks six parity, translation, alignment and counting statements.

[LaTeX](three-batch-threshold.tex) · [Lean](../lean/Orientation.lean) · [Axioms](../verification/Orientation.txt) · [Python](../checks/check_orientation.py) · [Output](../checks/orientation-checks.txt)

### [Two Batches for Quantitative Group Testing at Second Order](two-batch-threshold.pdf)

The construction applies to every density and attains the unrestricted coefficient near half density. Section 6 treats the posterior covariance under independent revelation. Lean checks eight finite identities and implications for column restrictions, sign shifts, regression and masking.

[LaTeX](two-batch-threshold.tex) · [Lean](../lean/RestrictedColumns.lean) · [Axioms](../verification/RestrictedColumns.txt) · [Python](../checks/check_restricted_columns.py) · [Output](../checks/restricted-columns-checks.txt)

### [Two Batches for Very Sparse Quantitative Group Testing](exterior-batches.pdf)

The construction assigns readable bits to subsets of active buckets. For $B\ge 2^{\ell^\beta}$ with fixed $0<\beta\le1$ it attains coefficient $\beta$. Six Lean results concern the local read rule and algebraic identities. The exterior basis change and probability estimates are on paper.

[LaTeX](exterior-batches.tex) · [Lean](../lean/ExteriorIncidence.lean) · [Axioms](../verification/ExteriorIncidence.txt) · [Python](../checks/check_exterior.py) · [Output](../checks/exterior-checks.txt)

### [Two-Batch Quantitative Group Testing with Short Addresses](short-addresses.pdf)

Allocating different coordinates to different occupancies gives coefficient $2/3$ at $n=k^2$. Theorem 2 is restricted to the class in Section 6. Five Lean statements concern distances, list contraction, membership, rounding and disagreement counts.

[LaTeX](short-addresses.tex) · [Lean](../lean/AddressAllocation.lean) · [Axioms](../verification/AddressAllocation.txt) · [Python](../checks/check_allocation.py) · [Output](../checks/allocation-checks.txt)

### [Two-Sample Converses for Batched Quantitative Group Testing](two-samples.pdf)

Theorem 1 bounds the gain for any fixed number of batches. At $n=k^2$, Theorem 2 concerns local first answers and Theorem 3 treats every subset of the rows of a typical fair matrix. Corollary 1 is a necessary condition for a general first design. Lean checks seven algebraic implications under the stated hypotheses.

[LaTeX](two-samples.tex) · [Lean](../lean/TwoSamples.lean) · [Axioms](../verification/TwoSamples.txt) · [Python](../checks/check_samples.py) · [Output](../checks/sample-checks.txt)

### [A Growing Second-Order Gain from Two Batches in Sparse Quantitative Group Testing](cycle-feedback.pdf)

Alternating perfect matchings give an elementary example of a growing gain for sparse inputs. The rate is weaker than the general two-batch construction above. Lean checks four results for alternating cycles, parity counts and the squared contrast.

[LaTeX](cycle-feedback.tex) · [Lean](../lean/CycleFeedback.lean) · [Axioms](../verification/CycleFeedback.txt) · [Python](../checks/check_cycle_feedback.py) · [Output](../checks/cycle-feedback-checks.txt)

## Reproduction

From the repository root run `python checks/run_all.py` for the numerical examples and `python lean/verify_all.py --records` for file hashes and saved dependencies. For a fresh single-file Lean check, use `python lean/verify_all.py --wasm PATH_TO_CHECKER --only TwoSamples`. The [verification notes](../verification/README.md) describe the external Lean environment. To compile a paper, run Tectonic on the corresponding source in this directory.

These are research preprints. Each paper describes the use of AI in its preparation. When citing a specific result, use the author, title and year of the corresponding paper and a link to that PDF.
