# A Sharp Success Exponent for Adaptive Quantitative Group Testing

**Helin Zhao** · Research preprint

Beijing Starixs Technology Co., Ltd. · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Main paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof companion](paper/companion.pdf) · [中文导读](docs/guide-zh.md)

A quantitative test counts the marked items in a chosen subset. Can we reduce the number of tests by choosing the next pool after seeing the earlier answers? For a growing known number of marks, the leading threshold stays the same. The savings appear in the next term.

## The main paper

Let $k$ be the number of marks among $n\ge2k$ items and let $H=\log_2\binom nk$. Every execution uses at most $q$ tests. The decoder may list up to $L$ possible supports. If $k\to\infty$, $q\log_2 k/H\to c$ and $(\log_2 L)/H\to\lambda$, the optimal success probability satisfies

$$
\lim\frac{\log_2 P}{H}=-\max\{1-c/2-\lambda,0\}.
$$

The exponent holds both for fixed tests and for arbitrary feedback, with deterministic uniform-average success or randomized worst-input success. A zero exponent alone does not imply high success.

[Sections 2–3](paper/main.pdf) prove the exponent by bounding the number of answer sequences and the number of supports sharing each sequence. Section 4 treats zero error. A fixed first batch and at most one further test suffice at leading order. Sections 5–7 discuss unknown weight, exact decoding losses and delayed feedback. The [proof companion](paper/companion.pdf) gives the discrete argument and alternative proofs.

## Two extensions on delayed feedback

Write $\ell=\log_2 k$ and $g=\log_2\ell$. For one guess and vanishing error, compare hard budgets by $2H/q=\ell+a g+o(g)$. A larger $a$ means fewer tests.

[**The Second-Order Threshold for Adaptive Quantitative Group Testing**](extensions/three-batch/main.pdf) proves that three batches attain $a=1$, matching unrestricted feedback at this scale. It also determines the list success exponent in this window. [Proof and source](extensions/three-batch/)

[**Two Batches for Quantitative Group Testing at Second Order**](extensions/two-batch/main.pdf) studies what the first measurements must reveal. At $n=k^2$, the construction attains $a=2/3$. Corollary 1 proves this is optimal if we retain those first measurements and redesign the second batch. With both batches free to change, the optimal coefficient remains between $2/3$ and $1$. [Proof and appendices](extensions/two-batch/)

Both extensions allow exhaustive decoding and aim for error tending to zero. The zero-error result of the main paper requires recovery on every input.

[Guide to the proofs](extensions/README.md) · [中文双抽样导读](docs/two-samples-zh.md) · [Mathematical review in Chinese](docs/review-zh.md)

## Prior work on binary weighing

[Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.25025837) proves the zero-error leading constant on the full cube, including signed queries, and gives an expected-cost lower bound. The [Matpic essay](https://www.matpic.com/essays/how-few-distances-fix-a-word/) stated the leading-order conclusion earlier. Section 5 applies He's argument to a distribution with one input per leaf to bound list success. The main results concern known weights growing up to half the population, including vanishing densities.

## Verification and citation

The [formal audit](verification/formal-audit.md) states what is proved in the 17 standalone Lean files. The extensions have checked finite lemmas and algebraic implications. Their asymptotic theorems are written proofs. The [reproduction guide](verification/README.md) covers the [recorded dependencies](verification/targets.txt), [numerical checks](checks/) and [file hashes](SHA256SUMS).

These are research preprints. The papers disclose the use of OpenAI Codex and the main paper describes the contribution of DeepSeek Harness. Please cite the paper containing the result used. [Citation metadata](CITATION.cff)

## Reproduce

Run the following commands from the repository root. The first checks hashes and saved Lean reports. A fresh Lean run needs an external toolchain as described in the [verification guide](verification/README.md). The second reproduces the finite calculations.

```sh
python lean/verify_all.py --records
python checks/run_all.py
```

To build any of the three papers, run `tectonic main.tex` inside [paper](paper/), [extensions/three-batch](extensions/three-batch/) or [extensions/two-batch](extensions/two-batch/). Run `tectonic companion.tex` in [paper](paper/) for the proof companion.
