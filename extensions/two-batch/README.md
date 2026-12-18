# Two Batches for Quantitative Group Testing at Second Order

[Paper](main.pdf) · [LaTeX](main.tex) · [中文导读](../../docs/two-samples-zh.md) · [Three batches](../three-batch/main.pdf)

## Main argument

Theorem 1 allocates address coordinates across possible numbers of occupied buckets. Theorem 2 bounds the information available with a fixed number of batches. Theorem 3 uses the local information in the first answers to sharpen that bound. Corollary 1 joins the construction and the converse at $n=k^2$. It fixes a sequence of first batches that attains coefficient $2/3$ and allows **any** second pools.

The optimal coefficient with unrestricted first measurements remains open. Corollary 2 gives a necessary condition on a better first design.

| Part | Question | Proof |
|---|---|---|
| Sections 1–4 | How can we make a common address bit useful before we know which buckets are occupied? | [Statements](main.tex) and [construction](construction.tex) |
| Sections 5–8 | How much information can a second batch reveal if two different samples can both predict the counts? | [Sampling bounds and their application](converses.tex) |
| Section 9 | Which part of the design would have to change? | [Discussion](main.tex) |

## Appendices

| Appendix | Result | Source |
|---|---|---|
| A | Theorem 4 gives coefficient $1/3$ at every density and one near half density. | [All densities](all-densities.tex) |
| B | Theorem 5 uses a shared bit for each subset when addresses are long enough. | [Exterior powers](long-addresses.tex) |
| C | Theorem 6 restricts the features a second pool reads within a group. Theorem 3 instead places conditions on the first answers. | [Feature bound](feature-bound.tex) |
| D | Theorem 7 controls every subset of rows in a typical dense first matrix. | [Dense first matrices](dense-matrices.tex) |
| E | Theorem 8 bounds the posterior covariance under independent revelation. | [Covariance](covariance.tex) |
| F | Corollaries 3–5 treat lists, long addresses and binary coin weighing. | [Lists](lists.tex) |
| G | Theorem 9 gives an elementary, weaker gain using the two perfect matchings of an even cycle. | [Cycles](cycles.tex) |

Run `tectonic main.tex` in this directory. The files in the table are included by the main source and share its notation, equation references and bibliography. The [verification guide](../README.md#verification) identifies the finite lemmas checked in Lean.
