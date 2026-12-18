# What changes when feedback is delayed?

[Main paper](../paper/main.pdf) · [Proof companion](../paper/companion.pdf) · [中文导读](../docs/guide-zh.md)

The main paper fixes the leading threshold. The two papers here ask how many batches are needed for the smaller saving that becomes visible near this threshold. All tests in a batch are specified before any of its answers arrive. The number of tests is bounded on every execution.

[**Three batches**](three-batch/main.pdf) attain the full second-order coefficient with two opportunities to adapt. [Proof guide and source](three-batch/)

[**Two batches**](two-batch/main.pdf) leave one opportunity to adapt. The construction and converse meet at $n=k^2$ when the first design is fixed as in Corollary 1. The unrestricted two-batch problem at this density remains open. [Proof guide and appendices](two-batch/) · [中文导读](../docs/two-samples-zh.md)

The bounds below are for a uniform set of $k$ marks, $k\to\infty$, $n\ge2k$ and one guess. The constructions have vanishing error and permit exhaustive decoding. The upper bounds on the coefficient apply even to success bounded away from zero. A uniform permutation gives the randomized worst-input guarantee.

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

## Verification

The six rows correspond to proof techniques in the two papers. The Lean files check selected finite identities and implications. The entropy estimates, construction probabilities and asymptotic theorems are written arguments. The programs test finite examples.

| Where to read | Supporting files |
|---|---|
| Three batches, Sections 2–4 | [Lean](../lean/Orientation.lean) · [Axioms](../verification/Orientation.txt) · [Python](../checks/check_orientation.py) · [Output](../checks/orientation-checks.txt) |
| Two batches, Appendices A and E | [Lean](../lean/RestrictedColumns.lean) · [Axioms](../verification/RestrictedColumns.txt) · [Python](../checks/check_restricted_columns.py) · [Output](../checks/restricted-columns-checks.txt) |
| Two batches, Appendix B | [Lean](../lean/ExteriorIncidence.lean) · [Axioms](../verification/ExteriorIncidence.txt) · [Python](../checks/check_exterior.py) · [Output](../checks/exterior-checks.txt) |
| Two batches, Sections 2–4 and Appendix C | [Lean](../lean/AddressAllocation.lean) · [Axioms](../verification/AddressAllocation.txt) · [Python](../checks/check_allocation.py) · [Output](../checks/allocation-checks.txt) |
| Two batches, Sections 5–8 and Appendix D | [Lean](../lean/TwoSamples.lean) · [Axioms](../verification/TwoSamples.txt) · [Python](../checks/check_samples.py) · [Output](../checks/sample-checks.txt) |
| Two batches, Appendix G | [Lean](../lean/CycleFeedback.lean) · [Axioms](../verification/CycleFeedback.txt) · [Python](../checks/check_cycle_feedback.py) · [Output](../checks/cycle-feedback-checks.txt) |

See the [formal audit](../verification/formal-audit.md#batched-testing) for the hypotheses and limits, and the [reproduction guide](../verification/README.md) for the checking commands.

The [earlier manuscripts](https://github.com/ZHLins/adaptive-qgt/tree/6e5a08a16579b63d9d2c7a6cd3df1fe9b854e7a6/extensions) remain available for tracing previous citations. The current papers share one bibliography per PDF. Each discloses AI assistance.
