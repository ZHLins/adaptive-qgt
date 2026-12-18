# A Sharp Success Exponent for Adaptive Quantitative Group Testing

**Helin Zhao** · Research preprint

Beijing Starixs Technology Co., Ltd. · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Proof companion](paper/companion.pdf) · [Batched testing](extensions/README.md) · [Lean proof index](verification/formal-audit.md) · [Reproduction notes](verification/README.md)

A quantitative test returns the exact number of marked items in a chosen subset. Can choosing each subset after seeing earlier answers reduce the leading number of tests? For a growing known number of marked items, the paper derives a negative answer under a hard test budget. It also quantifies how quickly the chance of recovery decays below the threshold.

[中文导读](docs/guide-zh.md) · [数学与文献复核](docs/review-zh.md) · [Citation](CITATION.cff)

## Reading the paper

Start with the example in Section 1. A carefully chosen history can make the next count uniform over every value from zero to $k$. Can a strategy repeat this often enough to save tests? Sections 2 and 3 answer by counting how many different answer sequences are possible and how many inputs can give the same sequence. Section 4 asks how to keep even the largest such set small enough to finish with one last test. The main proofs can be read independently of both appendices.

## Results

Write $H=\log_2\binom{n}{k}$, assume $k\to\infty$ and $n\ge 2k$, and allow a list of at most $L$ supports. If $q\log_2 k/H\to c$ and $(\log_2 L)/H\to\lambda$, the optimal success probability satisfies

$$
\lim\frac{\log_2 P}{H}=-\max\{1-c/2-\lambda,0\}.
$$

The exponent holds with arbitrary feedback and with fixed tests. The criteria are uniform-average success and randomized worst-input success. On the critical line a zero exponent alone does not imply high success.

| Where | Result |
|---|---|
| Sections 2 and 3 | A transcript bound and a matching success exponent via independent binary tests |
| Section 3.2 | Partial recovery for sparse supports. A list of $L$ guesses of size $k$, each allowed to miss up to $(\delta+o(1))k$ marks, has exponent $-\max\{1-\delta-\lambda-c/2,0\}$. |
| Section 4 | A zero-error existence proof with a fixed first batch and at most one further test. Efficient first-batch construction and decoding remain open. |
| Section 4.3 | For zero-error lists with L tending to infinity the normalized cost is 2(1−λ) + o(1), even for fixed tests. [GrowingLists.lean](lean/GrowingLists.lean) proves the limit and a finite moment inequality. |
| Section 5 | Uniform-average list success on the full binary cube and a comparison with the posterior variance proof of He |
| Section 6 and Appendix A | How the number of inputs sharing each answer sequence determines the decoding loss. The appendix proves the seven-item optima of 20/21 and 1. |
| Section 7 | What changes when feedback is delayed until an entire batch is complete |
| Appendix B | Formal scope and correspondence. The [proof companion](paper/companion.pdf) develops the discrete argument and alternative proofs. |

## What can feedback save beyond the leading term?

Write $\ell=\log_2 k$ and $g=\log_2\ell$. With one guess and vanishing error, compare budgets by $2H/q$. A larger denominator means fewer tests. A fixed design permits at most $\ell+O(1)$ for success bounded away from zero. Three batches attain $\ell+g-O(\log g)$, which matches the coefficient of $g$ attainable with unrestricted feedback.

**At $n=k^2$, the optimal two-batch coefficient is still between $2/3$ and $1$.** The [short-address construction](extensions/short-addresses.pdf) attains the lower endpoint. The [two-sample converse](extensions/two-samples.pdf) gives $2H/q\le\ell+g-\log_2 g+O(1)$ for every two-batch strategy. Its matching $2/3$ bound requires a restriction on the first answers.

| Question | Paper |
|---|---|
| What is the optimal second term with unrestricted feedback? | [Three batches and the success exponent](extensions/three-batch-threshold.pdf) |
| How much can two batches save for every density? | [General two-batch construction and the central layer](extensions/two-batch-threshold.pdf) |
| Can two batches attain coefficient one for very sparse inputs? | [Long addresses and exterior powers](extensions/exterior-batches.pdf) |
| How does one reach $2/3$ at $n=k^2$? | [Short addresses](extensions/short-addresses.pdf) |
| What limits the benefit of a second batch? | [Two-sample converses](extensions/two-samples.pdf) |
| How can a count acquire extra variance? | [Even cycles and alternating matchings](extensions/cycle-feedback.pdf) |

[All six extensions, sources and checks](extensions/README.md) · [中文导读与证明范围](docs/two-samples-zh.md)

The second-order constructions allow vanishing error and exhaustive decoding. The single final test in Theorem 2 of the main paper instead guarantees zero error at the leading order.

## Prior work on binary weighing

[Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.25025837) proves the zero-error leading constant on the full cube, including signed queries, and gives an expected-cost lower bound. The [Matpic essay](https://www.matpic.com/essays/how-few-distances-fix-a-word/) stated the leading-order conclusion earlier. Section 5 applies He's argument to a distribution with one input per leaf to bound list success. The main results concern known weights growing up to half the population, including vanishing densities.

## Files

- [Paper](paper/main.pdf) and [proof companion](paper/companion.pdf) with their [main](paper/main.tex) and [companion](paper/companion.tex) LaTeX sources.
- [Lean proofs](lean/) and [saved reports](verification/) for 17 standalone developments. The [audit](verification/formal-audit.md) distinguishes alternative proofs from arguments checked directly.
- [Numerical checks](checks/) with expected outputs. The [manifest](SHA256SUMS) covers all repository files except itself.

## Where to start

| Goal | Entry point |
|---|---|
| Follow the seven-item decision tree | Read `seven_transcript` in [verify.py](checks/verify.py) alongside [SevenQueries.lean](lean/SevenQueries.lean). Both use item numbers 1 through 7. |
| Follow the success exponent | [Feedback.lean](lean/Feedback.lean) gives the discrete route. [GaussianTree.lean](lean/GaussianTree.lean) develops the analytic bounds in Sections 2 and 5. |
| Check zero-error recovery | [SharpLower.lean](lean/SharpLower.lean) and [SharpUpper.lean](lean/SharpUpper.lean) treat exact recovery. [GrowingLists.lean](lean/GrowingLists.lean) treats Proposition 1. |
| Find a corollary or check the scope of a result | The [audit table](verification/formal-audit.md) gives the theorem names, models and proof differences. |

Each Lean file can be checked on its own. The offline checker reads one source at a time, so some files include the same definitions and lemmas. Check the files separately. There are 125 selected declaration reports for the main paper and proof companion, plus 36 for the extensions. The total of 161 counts declarations per file, including repeated names. For the extensions, Lean checks selected finite results and algebraic steps. The asymptotic results are paper proofs.

## Reproduce

The [discrete proof guide](lean/DiscreteConverse.md) explains the discrete count and the [verification notes](verification/README.md) explain the numerical checks. The paper discloses assistance by OpenAI Codex (GPT-6) and DeepSeek Harness.

Use Python 3.10 or later. The first command runs nine numerical programs and compares their outputs with the saved records. The second verifies the hashes and recorded Lean dependencies without rerunning Lean. Both use only the Python standard library. The third command reruns all 17 Lean files one at a time with an external wasm64 checker containing check.mjs, Lean 4.36.0 and Mathlib 4.36.0.

```sh
python checks/run_all.py
python lean/verify_all.py --records
python lean/verify_all.py --wasm PATH_TO_CHECKER
```

For one proof, append e.g. `--only GrowingLists`. The script checks one file at a time. The saved runs used WebAssembly. A native alternative, untested here, is to run `python PATH_TO_REPO/lean/verify_all.py` from a compatible Mathlib project with Lake. For a quick proof using only Std, select SevenQueries. For the additional moment argument in Proposition 1, see the [counting note](verification/growing-list-review.md).

The PDFs were built with Tectonic. Each LaTeX source has its own bibliography. Run `tectonic main.tex` and `tectonic companion.tex` in `paper/`, or `tectonic two-samples.tex` in `extensions/` for the two-sample paper. Different TeX engines or fonts can change pagination.
