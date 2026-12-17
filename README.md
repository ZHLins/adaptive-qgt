# A Sharp Success Exponent for Adaptive Quantitative Group Testing

**Helin Zhao** · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722) · Beijing Starixs Technology Co., Ltd. · Research preprint · First edition

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Proof companion](paper/companion.pdf) · [Lean proof index](verification/formal-audit.md) · [Reproduction notes](verification/README.md)

A quantitative test returns the exact number of marked items in a chosen subset. Can choosing each subset after seeing earlier answers reduce the leading number of tests? For a growing known number of marked items, the paper derives a negative answer under a hard test budget. It also quantifies how quickly the chance of recovery decays below the threshold.

[中文导读](docs/guide-zh.md) · [数学与文献复核](docs/review-zh.md) · [Citation](CITATION.cff)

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
| Section 6 | A finite example where feedback improves optimal list success from 20/21 to 1 |
| Appendix A | Formal scope and correspondence. The [proof companion](paper/companion.pdf) develops the discrete argument and alternative proofs. |

## Prior work on binary weighing

[Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.25025837) proves the zero-error leading constant on the full cube, including signed queries, and gives an expected-cost lower bound. The [Matpic essay](https://www.matpic.com/essays/how-few-distances-fix-a-word/) stated the leading-order conclusion earlier. Section 5 applies He's argument to a distribution with one input per leaf to bound list success. The main results concern known weights growing up to half the population, including vanishing densities.

## Files

- [Paper](paper/main.pdf) and [proof companion](paper/companion.pdf) with their [main](paper/main.tex) and [companion](paper/companion.tex) LaTeX sources.
- [Lean proofs](lean/) and [saved reports](verification/) for eleven standalone developments. The [audit](verification/formal-audit.md) distinguishes alternative proofs from arguments checked directly.
- [Numerical checks](checks/) with expected outputs. The [manifest](SHA256SUMS) covers all repository files except itself.

## Where to start

| Goal | Entry point |
|---|---|
| Follow the seven-item decision tree | Read `seven_transcript` in [verify.py](checks/verify.py) alongside [SevenQueries.lean](lean/SevenQueries.lean). Both use item numbers 1 through 7. |
| Follow the success exponent | [Feedback.lean](lean/Feedback.lean) gives the discrete route. [GaussianTree.lean](lean/GaussianTree.lean) develops the analytic bounds in Sections 2 and 5. |
| Check zero-error recovery | [SharpLower.lean](lean/SharpLower.lean) and [SharpUpper.lean](lean/SharpUpper.lean) treat exact recovery. [GrowingLists.lean](lean/GrowingLists.lean) treats Proposition 1. |
| Find a corollary or check the scope of a result | The [audit table](verification/formal-audit.md) gives the theorem names, models and proof differences. |

Each Lean file can be checked on its own. The offline checker reads one source at a time, so some files include the same definitions and lemmas. Check the files separately. The 125 reports count selected declarations per file, including repeated names.

## Reproduce

The [formal audit](verification/formal-audit.md) maps the results to eleven standalone Lean files. The [discrete proof guide](lean/DiscreteConverse.md) explains the discrete count and the [verification notes](verification/README.md) explain the numerical checks. The paper discloses assistance by OpenAI Codex (GPT-6) and DeepSeek Harness.

Use Python 3.10 or later with assertions enabled. See the [additional moment argument](verification/growing-list-review.md) for Proposition 1. The first three commands run finite checks. The fourth checks hashes and saved reports without running Lean. These commands use only the Python standard library. The fifth reruns Lean with the external offline wasm64 checker containing check.mjs, Lean 4.36.0 and Mathlib 4.36.0.

```sh
python checks/verify.py
python checks/growing_lists.py
python checks/quadruples.py
python lean/verify_all.py --records
python lean/verify_all.py --wasm PATH_TO_CHECKER
```

For one proof, append e.g. `--only GrowingLists`. The script checks one file at a time. The saved runs used WebAssembly. A native alternative, untested here, is to run `python PATH_TO_REPO/lean/verify_all.py` from a compatible Mathlib project with Lake. For a quick proof using only Std, select SevenQueries. The numerical output should match [checks.txt](checks/checks.txt), [growing_lists.txt](checks/growing_lists.txt) and [quadruples.txt](checks/quadruples.txt).

The PDF was built with Tectonic. To rebuild the self-contained source, run `tectonic main.tex` and `tectonic companion.tex` in the paper directory. Different TeX engines or fonts can change pagination.
