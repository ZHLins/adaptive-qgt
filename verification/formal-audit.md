# Lean verification record

The 17 files are **standalone developments**. Check one at a time. Shared definitions and proofs recur because the offline checker elaborates one source at a time. Do not concatenate them or import them together. Repeated theorem names in the dependency reports count once per file and do not represent independent replications.

All 17 distributed sources were checked directly. Each file contains the dependency commands listed in its report. The [verification script](../lean/verify_all.py) handles all files through the same interface.

## Main paper and proof companion

| Manuscript | Source and main declaration | Meaning and boundary |
|---|---|---|
| Proposition 1 and companion A.10 | GrowingLists, QGT.Batch.exactMoment and QGT.Lists.growingLists | Real limit for the minimum deterministic hard budget, with either fixed or arbitrary feedback policies. Includes both endpoints and the finite moment estimate. |
| Companion A.1–A.5 and paper Theorem 1 | Feedback, QGT.Design.sharpExponent and reliable | Optimal deterministic uniform-average success and a matching sequence of fixed tests. Includes the zero-rate endpoint and convergence to one strictly above threshold. |
| Reduction to uniform inputs | Symmetry, QGT.Sym.det_iff and arbitraryUpper | Real-weight finite lotteries and the permutation argument. An arbitrary common seed space with measurable success events cannot improve the bound. A seed determines one of finitely many successful input sets. |
| Theorem 1 | WorstRate, QGT.Sym.worstExponent | For either value of fixed, Best combines an attained finite-lottery worst-input lower bound with a deterministic average upper bound. The two coincide by symmetry. The general-seed result is checked separately in Symmetry with the same model. |
| Corollary 2 | PartialRecovery, QGT.Sym.partialExponent | Known weight, n/k tending to infinity, 0 ≤ d ≤ k, guesses of size k, either test class. Includes variance, concentration, uniform comparison, a common design, blind lists, the limit and strict supercritical reliability. The formal converse uses the upper bound 2^k times binom(n,d) for the ball. |
| Theorem 2, lower bound | SharpLower, QGT.LB.explicitLower | Every injective adaptive transcript obeys 2H/(ℓ+g+4) ≤ q for all large k uniformly in n ≥ 2k. Uses a weighted tree sum. |
| Theorem 2, upper bound | SharpUpper, QGT.Batch.explicitUpper | An injective design with ceil(2H/(ℓ−g−12)) fixed rows and one row depending on their answers. The finite core is twoBatch. Includes the disjoint bases probability bound and the real minor argument. This is an existence result. |
| Corollary 1 | StoppingAlgorithm, QGT.Sym.actualExpectedCost | For 0 < ρ ≤ 1 the optimal expected cost divided by H/ℓ tends to 2ρ for each criterion. An algorithm has a common query tree, a finite integer stopping time constant on each stopped history, and one decoder on actual transcripts. The equivalence with the cutoff formulation is proved by algorithmIff. The feasible set admits finite lotteries or measured seeds with measurable success, tail and truncated hit events. The theorem costIff identifies a cost bound on the nonnegative integral with the corresponding inequalities for all finite tail sums. The upper bound uses twoBatchAsymptotic. It needs only the leading term. SharpUpper proves the sharper remainder in explicitUpper. |
| Corollary 3 | FullCube, QGT.Sym.cubeExponent | Deterministic uniform-average optimum over the cube for either test class, with the auxiliary weight set to floor(n/2). Uses complementation and the central layer. No signed-query theorem is asserted. |
| Section 6 and Appendix A | SevenQueries, Seven.actualOptima | allPairs covers exactly the 21 ordered-by-index pairs. queryCount checks membership counts. noCarry and packed link the column codes to actual answers. The upper bound quantifies over all three fixed subsets and legal decoders. Both lower bounds use explicit decoders on transcripts. |
| Section 2 | GaussianTree, QGT.Gauss.viaKL and gaussianList | The relative entropy update, squared error along every path, separation of translated unit boxes, Gaussian product masses, smoothed KL, optimal variance and leaf-to-list conversion. |
| Section 5 | GaussianTree, QGT.Gauss.posteriorList and posteriorLayer | Exact conditional means, squared innovations, the full-cube variance budget and the sparse posterior entropy calculation. |

Here H is log₂ binom(n,k), ℓ is log₂ k and g is log₂ ℓ. Natural logarithms give the same ratios in the limit statements. All growth assumptions are in the theorem signatures and the Family structure. A zero exponent alone does not imply convergence of the success probability to one.

## Growing-list theorem

The parameter fixed is a Boolean. The policy receives a reverse list of exact subset counts. A fixed policy must ask the same question at any two histories of equal length. The optimization ranges over actual integer budgets. Theorem decoderIff gives the equivalence between bounded answer fibers and a legal decoder. Theorem attained proves that the natural infimum is feasible eventually. Sequence assumes growing weight and list bound, eventually twice the weight at most the population, and convergence of the list rate. It permits L above the population of supports while requiring limiting list rate in [0,1]. This includes every case of Proposition 1. The natural logarithms cancel in the rates.

The proof uses the weighted adaptive lower bound with terminal multiplier L. For positive list rate, momentAux controls mixed moments of the number of robust tuples and the size of the fiber. The finite theorem exactMoment uses an exponential with argument minus half the row count times log b. The construction uses a more general version with a lower bound on b. At zero list rate, zeroRate uses a fixed tuple length and a separate estimate for short differences. This route does not formalize the manuscript's multiplicity proof line by line.

## Reading the analytic proof

In GaussianTree the function B is in nats. Thus exp(B) equals the paper's 2 raised to B in bits. The file uses finite sets of inputs and histories padded to the query depth. representatives selects one input per reachable transcript. Under the uniform law on those inputs the conditional means are ordinary finite averages. Theorems conditionalMean, martingale and pythagoras give the two conditional mean identities and the exact variance decomposition. totalVariance bounds the sum before division by the number of representatives. The common Gaussian parameter is optimized once at the root. This gives the conditional entropy and Jensen bound in Section 5. On the fixed layer, towerDebt, entropyDebt and sparseVariance give the posterior proof with the same radius as Section 2.

Theorem separate uses open-left, closed-right intervals. The functions boxMass and logBox use products of one-dimensional integrals and sums of integrated log densities. Theorems meanLog, smoothedKL, uniformEntropy and viaKL evaluate the comparison on the disjoint unit boxes. This proof specializes to the smoothed leaf distribution. It does not develop an abstract library for differential entropy. Theorems gaussianList and posteriorList are finite deterministic count bounds. The random seed reduction and limiting exponents have their own proofs.

In StoppingAlgorithm, tailIntegral works with a nonnegative Lebesgue integral. FinTrials uses finite real weights and Trials uses a common probability law. The algorithm carries an integer time function and the proof of causality. Time is finite for each seed and input. Realization in both directions preserves the specified success event on the layer. In SevenQueries, subsets are represented by membership in lists and decisions by three conditional queries. This is a standalone finite testing model. A conversion to every other file's Plan type is outside the check.

### From the formal statements to the paper

The [proof companion](../paper/companion.pdf) develops the discrete argument and explains differences between the models. There is no single equivalence theorem connecting all of them.

The Gaussian proof evaluates the product density one coordinate at a time. For precision $\beta>0$, the integral of the logarithm of the density $\sqrt{\beta/\pi}\exp(-\beta x^2)$ on a unit interval centered at $z$ is

$$
-\tfrac12\ln(\pi/\beta)-\beta(z^2+1/12).
$$

The error boxes are disjoint. Their Gaussian masses sum to at most one by induction on the tree. The relative entropy comparison optimizes over $\beta$ and yields the transcript bound in nats after multiplying the bound in bits by $\ln 2$. Conditional expectations in Section 5 are finite averages over representatives sharing a history.

Lean uses a weighted tree count for the zero-error converse and a real group algebra for the atom estimate. The tuple argument constructs the tuple and disjoint real bases under its stated hypotheses. For the cube, it embeds $x$ as $(x,1-x)$ of weight $n$ and queries the first half. For Proposition 1 at positive list rate, the moment argument appears in Section A.10 of the companion.

## Batched testing

The [two extension papers](../extensions/README.md) have 36 reports across six files. These check finite statements and algebraic implications under their hypotheses. The construction probabilities, asymptotic bounds, entropy models and theorems of those papers remain written proofs.

| Source | Scope |
|---|---|
| Orientation | Parity and shift identities, orientation alignment, primary counts, disagreements and dummy range |
| RestrictedColumns | Restrictions, centered words, signed shifts, flip counts, binary regression and covariance |
| ExteriorIncidence | Read and fill maps in the transformed coordinates, completion of a square, triple shifts and signed pools |
| AddressAllocation | Hamming distance and contraction, a pool bound, rounding and disagreement arithmetic |
| TwoSamples | Rounding, algebra for common information and conditional mutual information, the site bound, discrete concavity and a slope comparison |
| CycleFeedback | Feasibility and alternation, parity counts and squared contrast |

## Recorded runs

Lean 4.36.0 wasm64 with Mathlib 4.36.0 where needed, strict mode and warnings treated as errors. Exit codes link to the saved output. The reports below cover 161 selected declaration occurrences across the files, 125 for the main paper and companion and 36 for batched testing. Each report examines transitive axiom dependencies. Every reported set is contained in {propext, Classical.choice, Quot.sound}. See [targets](targets.txt) for the list and the repository manifest for file integrity.

| File | Exit | Reports | SHA-256 of distributed source |
|---|---:|---:|---|
| [Feedback](../lean/Feedback.lean) | [0](Feedback.txt) | 23 | `5c7b7c5caad3362d2ed6f318691fd50c77cbb6228c9a88e490681cb80c90400b` |
| [Symmetry](../lean/Symmetry.lean) | [0](Symmetry.txt) | 4 | `7cf17b0944143f32524b2b4becf2e742994a1f9e3594f088246b042a281201e6` |
| [WorstRate](../lean/WorstRate.lean) | [0](WorstRate.txt) | 1 | `8b53d91202d9df5dae21ee1c84c219d2c16e7a9f306a3f13850306c5c5d26d9b` |
| [PartialRecovery](../lean/PartialRecovery.lean) | [0](PartialRecovery.txt) | 10 | `fe3a7d8d9bfb38fdadde1074fa1dd2001c440635d7b22e1fb730d09f139a8fd7` |
| [SharpLower](../lean/SharpLower.lean) | [0](SharpLower.txt) | 3 | `02a4a8966e3e7dfce36b8578c61c7b9860f4baa5ffb18c099c942530c37d14af` |
| [SharpUpper](../lean/SharpUpper.lean) | [0](SharpUpper.txt) | 11 | `a4a24b78c587e0632f7bd67841af7e5d432bcdbf54eba3cf0957075895b742b6` |
| [StoppingAlgorithm](../lean/StoppingAlgorithm.lean) | [0](StoppingAlgorithm.txt) | 23 | `b84c4aada3dae7cba03f4aceec040b6291572713603550c62c9544cd41bbb8f9` |
| [FullCube](../lean/FullCube.lean) | [0](FullCube.txt) | 2 | `82ec4d74466ad7bd7f2d5968be0089a19c520619770f94796e33ad5964317df1` |
| [SevenQueries](../lean/SevenQueries.lean) | [0](SevenQueries.txt) | 8 | `1f5cdd191eb6279afa9ddf857a6bee7d79baac1dbd0307ea8ab3cc28af269dd1` |
| [GaussianTree](../lean/GaussianTree.lean) | [0](GaussianTree.txt) | 33 | `9c4ce3efbfe38df7f95d95abbd26d7a743f0ba9c46b68d40c691a6adf69aac07` |
| [GrowingLists](../lean/GrowingLists.lean) | [0](GrowingLists.txt) | 7 | `6dd74b4dd4312fa0d8e19dbdf8737c878660d3cf8400125a5989c0480c079730` |
| [Orientation](../lean/Orientation.lean) | [0](Orientation.txt) | 6 | `11c7e062060c05cd56fb3a53eb71ca6e07c924e5737fc8b40dad3a7124903fbc` |
| [RestrictedColumns](../lean/RestrictedColumns.lean) | [0](RestrictedColumns.txt) | 8 | `5248663a2f179701b579a08427061a75a1d6a82943a891f6f17f8d546b6af032` |
| [ExteriorIncidence](../lean/ExteriorIncidence.lean) | [0](ExteriorIncidence.txt) | 6 | `951f455fa34bc884faa5b68b9e4c0269bfe559215e1c18c0ab0cdcc7644546b0` |
| [AddressAllocation](../lean/AddressAllocation.lean) | [0](AddressAllocation.txt) | 5 | `5e28abe15b524f0bcef045ecfdb1f6ee122e04d70aeb5501b8f3b372ee28472f` |
| [TwoSamples](../lean/TwoSamples.lean) | [0](TwoSamples.txt) | 7 | `1ba9dd5d00626c8b0dc140a0aa8afc32d7b24e6d59d8b081e53151418e027786` |
| [CycleFeedback](../lean/CycleFeedback.lean) | [0](CycleFeedback.txt) | 4 | `a2cf438a95b3c55ea7b48c0265c3b1c073044ef6135b205ddb3e8ff1f7af68b3` |

The PartialRecovery log preserves an informational suggestion from ring during a tactic sequence. The tactic did not close that intermediate goal on its own. The enclosing proof finished, the checker returned zero and the reports include both restrictLimit and partialExponent.

The checks use an offline WebAssembly build. Native Lean and external peer review are outside this record. A replay of the saved reports only checks file integrity and reported dependencies. A fresh Lean run requires the external toolchain. The formal developments verify the displayed conclusions under their stated models. The Fourier proof of the atom estimate and the separate critical-window illustration remain paper arguments.

## Provenance

OpenAI Codex (GPT-6) wrote the formal developments and documentation using supplied mathematical notes and instructions. SharpUpper, StoppingAlgorithm and GrowingLists include intermediate Lean proofs for Lemma 5 from DeepSeek Harness. Codex completed the real-minor argument in this version. The paper describes AI assistance separately. The checker assesses the supplied formal statements and their proofs. It cannot establish originality or correspondence with every intended informal interpretation.
