# Reproduction and scope

## Lean

Use [verify_all.py](../lean/verify_all.py) from the repository root. The [audit table](formal-audit.md) maps the 17 standalone files to their results. All recorded runs used Lean 4.36.0 (wasm64), strict mode, warnings as errors and Mathlib 4.36.0 where needed. The checker and dependencies are external.

```sh
python lean/verify_all.py --records
python lean/verify_all.py --wasm PATH_TO_CHECKER --only SevenQueries
python lean/verify_all.py --wasm PATH_TO_CHECKER
```

The first command checks the repository manifest and compares saved reports against [targets.txt](targets.txt). It cannot establish that Lean ran. The second checks the small Std example. The third runs all 17 files sequentially. Supply the directory containing check.mjs and use Node.js with the offline checker. Without either flag the script invokes Lake from the current directory, which requires a compatible Mathlib project. Native Lean was not tested here.

Every source includes its own `#print axioms` commands. The script checks the reported names and rejects dependencies outside propext, Classical.choice and Quot.sound. Hashes are in the [manifest](../SHA256SUMS). Read the theorem statements for the precise hypotheses.

### Extension papers

The [extension index](../extensions/README.md) maps the two batched-testing papers to their six Lean files, reports, Python examples and expected outputs. For a fresh check of the two-sample inequalities use `python lean/verify_all.py --wasm PATH_TO_CHECKER --only TwoSamples`. The [audit table](formal-audit.md#batched-testing) lists the limits of the formal coverage. The asymptotic theorems of both extensions are written proofs.

To reproduce all nine numerical records, including the three for the main paper, run `python checks/run_all.py` with Python 3.10 or later. The script compares each program's standard output with the corresponding text file, ignoring line-ending conventions. A difference in a floating-point example can depend on the local math library.

### Feedback.lean

The [Feedback report](Feedback.txt) covers 23 declarations. The table also lists supporting definitions.

| Declaration in namespace QGT | Role |
|---|---|
| `transcript`, `reads` | Exact subset counts with access to the reverse history of answers. The prediction algorithm preserves the ordinary transcript. |
| `costBound` | Cumulative absolute error bound with simultaneous score and mass invariants |
| `codeBound`, `sameAnswers` | Bounded integer code and recovery of the answer list |
| `feedbackConverse` | Theorem 1 of the companion |
| `dyadic`, `strongConverse` | Power-of-two parameters and a finite count over seed-input pairs |
| `factorTwo` | Companion, equation (5), including the integer parameter selection |
| `Rate.fullLayer`, `Rate.layerSize`, `Rate.layerND` | Full binary layer of given weight and cardinality |
| `Rate.uniformCount`, `Rate.rationalBound` | Companion, equations (6) and (7) |
| `Rate.adaptiveLimsup`, `Rate.randomizedLimsup` | Asymptotic upper bound via rational tests, for the deterministic optimum and finite seed averages |
| `Rate.belowTwo` | Eventual decay for every dyadic tolerance when a fixed rational bound on the normalized budget is below two |
| `Rate.exchangeMono`, `Rate.uniformBlock` | Section 3.2, Lemma 3. Monotonicity of each coefficient and of the sum with natural weights |
| `Rate.adaptiveStrongConverse` | Base-two limsup bound via real logarithms |
| `Design.meanIdentity`, `Design.finiteAchievability` | Exact counting and deterministic list decoder |
| `Design.raw_estimate`, `Design.realized` | Distance split and embedding of fixed designs |
| `Design.sharpExponent`, `Design.reliable` | Both directions under uniform inputs and strict supercritical success |

See [the proof guide](../lean/DiscreteConverse.md) for how the rational tests encode the exponent. The Mathlib extension proves the real limit directly from equation (6) of the companion. The other ten files extend this coverage. Check their precise hypotheses in the audit.

## Python

Run `python checks/verify.py` without optimization flags. The script is deterministic. It enumerates small fixed designs and optimizes adaptive trees by dynamic programming. Replacing a test by its complement preserves its information when the weight is known. This symmetry reduces the enumeration. The remaining checks cover the mean candidate count, score updates for the analytic converse, selection of independent differences, joint atoms and conditional collision probabilities.

The 7-item example must produce the row `7 2 3 2 | 20 21 21`. For five items, two marked positions and three tests, the exact mean candidate count is 977/512. The script separately checks 217048 feasible row and answer sequences. Larger values of the parameters are handled by formulas, without constructing the large designs. The script also checks exchange-ball counts and the completion of local guesses in Section 3.2. It compares 7,470 local-weight pairs (counting each row budget separately) and verifies the formula for the expected number of competitors by enumerating all 4,096 two-row matrices on six items for every local weight. These finite checks do not certify the asymptotic result. The final table reports rounded normalized logs. A displayed zero may be due to rounding. See [checks.txt](../checks/checks.txt).

### Growing lists

[GrowingLists.lean](../lean/GrowingLists.lean) proves Proposition 1 for both test classes. Section A.10 of the proof companion describes the proof. The main declarations are QGT.Batch.exactMoment and QGT.Lists.growingLists. For a fresh run append `--only GrowingLists` to the WebAssembly command.

### Finite checks for Proposition 1

Run `python checks/growing_lists.py` from the repository root. For n = 10 and 12, k = n/2, D = 2 and 4, and r = 2, this counts ordered triples at pairwise distance greater than D. For three vertices this is exactly the affine-span condition. The code computes the number in every fiber of one test, grouping rows by weight and triples by their eight column multiplicities. It checks the tuple lower bound, the single-row collision bound and, for D = 2, the Markov bound on the largest fiber at each tested list size. This exercises both b = 1 and b = 2. The checks do not establish the general proposition.

See the [moment bound and quadruple checks](growing-list-review.md) for another counting proof at positive list rate and exact finite diagnostics for four points. Run `python checks/quadruples.py` and compare the output with [quadruples.txt](../checks/quadruples.txt). These checks extend the tests at r = 2 and include an example where pairwise separation does not imply affine separation.

## Paper

The paper and companion were built with Tectonic and checked visually. The article source is self-contained, with an inline bibliography. A different engine or font installation may change pagination. The public files contain no machine-specific directory dependencies.
