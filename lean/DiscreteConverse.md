# The uniform-average exponent in Lean

Companion to Feedback.lean. This proof uses an integer potential and a code for residuals. It corresponds to Section A of the proof companion. An analytic extension proves both directions for uniform inputs. Logs below have base two. Mathematical labels in parentheses are Lean declaration names.

## Finite theorem

Let \(n,k,t,s\) be positive integers. Suppose that \(n\le k2^h,\ 2k\le ts,\ t^2h\le q\). A deterministic procedure asks \(q\) adaptive binary-subset queries with integer counts on an input of weight \(k\). It returns at most \(L\) possible inputs. Then the number of distinct inputs correctly listed is at most

\[
                         L(64s)^q .
\]

This is QGT.feedbackConverse. All query and decoding rules are quantified over. The input is represented by a label x and a Boolean indicator marked x i on the first n coordinates. The theorem even permits distinct labels with identical indicators. A shorter procedure can pad its transcript with zero queries and ignore their answers.

## Integer weights

Put \(A=4kt\). Keep a nonnegative integer score \(f_i\) for each item, starting at zero. Use weights
\[
 w(u)=(A+1)^u A^{M-u},\qquad M=q(2k+1+s)+Ah .
\]
Only arguments in \([0,M]\) occur. Write \(W=\sum_i w(f_i)\). The identity \(A(w(u+1)-w(u))=w(u)\) gives monotonicity and the supporting-line bound
\[
 A w(v)+u w(v)\le A w(u)+v w(v).
\]
To see this, sum the first differences between the two arguments, bounding each by the slope at \(v\) in the appropriate direction. Consequently \(w(u+Ah)\ge 2^h w(u)\) whenever the arguments fit. These are step, tangent and doubleWeight.

For \(0\le d\le 2k\), we have \(2d\le A\) and \(2d^2\le As\). The tangent inequality at \(u+d\) gives \(A w(u+d)\le A w(u)+d w(u+d)\). It first implies \(w(u+d)\le 2w(u)\). Substituting into the incremental term, \(d(w(u+d)-w(u))\le (2d^2/A)w(u)\le s w(u)\). Hence
\[
 A w(u+d)\le (A+d+s) w(u).
\]
The formal proof clears the denominators (localGrowth).

For a query with bits \(r_i\) predict \(p=\lfloor k\sum_i r_i w(f_i)/W\rfloor\). After seeing count \(y\), add
\[
 d_i=\begin{cases}
 k-p+kr_i & y\ge p,\\
 p+k(1-r_i)& y<p
 \end{cases}
\]
to \(f_i\). Each increment is between zero and \(2k\). Over the marked items the sum of increments is exactly \(k(k+|y-p|)\) (trueGain). Over the entire population the weighted sum is at most \((k+1)W\) by rounding (prediction). Thus \(A W_{\rm new}\le(A+k+1+s)W\). The tangent inequality now gives \(W\le n w(q(k+1+s))\) after all tests (weightedStep, nextBound).

Let \(v=q(k+1+s)+Ah\). The doubling bound and the population hypothesis give \(W\le k w(v)\). Sum the tangent inequality at \(v\) over marked items, with \(u=f_i\). The resulting bound is \(\sum_{\rm marked} f_i\le k v\) (finishScore). Subtracting the deterministic baseline \(qk^2\) and dividing by \(k\) gives
\[
 \sum_j |y_j-p_j| \le q(1+s)+Ah\le4sq .
\]
Indeed \(Ah=4kth\le2st^2h\le2sq\). The induction in costBound carries both the potential and the true score. Neither is a hypothesis of the final theorem.

## Encoding

For each residual write \(|y-p|=us+r\), \(0\le r<s\). Store the sign and \(r\) as one digit of radix \(2s\), with zero assigned to the nonnegative case. Append \(u\) ones and a zero from the least significant end, followed by the rest of the code. The sum of quotients is at most \(4q\). More precisely the recursive bound with quotient allowance \(B\) is \((4s)^q2^B\) (pushBound, codeBound). Taking \(B=4q\) gives the claimed \((64s)^q\) range.

The next prediction depends only on the past answers and the chosen rule. Equal codes force equal first answers and equal tail codes (pushInj), so induction forces the entire answer lists to agree (sameAnswers). The reads theorem identifies the recorded answers with the ordinary adaptive transcript, which does not refer to weights. Each code therefore covers at most \(L\) successful inputs (coverByKeys, covered).

## Explicit deficit and asymptotic translation

Use \(t=2^a\) and \(s=2^{b+1}\) whenever \(k\le2^{a+b}\) and \(2^{2a}h\le q\). The count is then at most \(2^{(b+7)q}L\) (dyadic). Summing over any finite list of seeds, including repeated seeds, gives strongConverse.

In factorTwo the quantities \(\ell,g,m,l,h,J,D\) are all natural numbers. Suppose
\[
 2^{\ell-1}\le k\le2^\ell,\quad \ell\le2^g,\quad
 g+J+2\le\ell,\quad n\le k2^h,\quad kh\le2m,\quad m\le 2^J\ell q .
\]
For a duplicate-free population of at least \(2^m\) inputs of weight \(k\), with \(L\le2^l\), if
\[
               (\ell+g+J+17)q+2(D+l)\le 2m ,
\]
then \(2^D\) times the number of successful seed-input pairs is at most the number of all pairs. For nonempty populations and seed lists this gives success at most \(2^{-D}\). The formal proof takes \(a=\lfloor(\ell-g-J-2)/2\rfloor,\ b=\ell-a\).

## Uniform power bound and asymptotic exponent

The namespace `QGT.Rate` uses the earlier dyadic bound directly. The proof includes the full population, all budgets (even zero), the optimum over adaptive procedures, and a sequence quantified by `Eventually`. It avoids the positive lower bound on the budget required in the alternative statement `factorTwo`.

* `fullLayer`, `layerND`, `layerSize` and `populationBound` prove exact membership, absence of duplicates, Pascal cardinality and a lower bound on the number of weight-k words.
* `transcriptPrefix` and `padded` prove that extra answers can be discarded. `scales` chooses the dyadic parameters uniformly once k passes an explicit cutoff.
* `uniformCount` proves equation (6) of the companion. `maximizer` produces a strategy attaining the optimal count U. Decoders can include repetitions or invalid words. Such entries cannot increase the optimum. Lists can be shortened by dropping them.
* `rationalBound` proves (7) of the companion without using real logarithms. `Nlarge` and `optimumPositive` certify N at least two and U positive.
* `adaptiveLimsup` proves the optimal uniform-average converse using rational tests. `randomizedLimsup` proves the same upper bound for averages over nonempty finite seed lists, allowing repeated entries. Its cross-multiplied inequality is trivially true on empty lists, which have no probability interpretation.
* `belowTwo` proves actual decay. For one guess and any rational upper bound on normalized budget strictly below two, eventually 2^D U is at most N for every fixed precision D.

### Reading the quantifiers

Take any sequence of instances as in `Family`. For each positive m, interpret C(a,m) as c < a/m and V(b,m) as lambda < b/m. The predicates may represent irrational limits. `TestRate` asks that k^(qm) <= N^a eventually for every such a/m. `ListRate` asks the same of L^m <= N^b for every such b/m. Both follow from the upper halves of ordinary convergence. The theorem needs no matching lower estimates.

For each r/t > 0 strictly below 1 - c/2 - lambda, rational density gives a common denominator m and strict upper estimates a/m and b/m satisfying a*t + 2*b*t + 2*r*m < 2*m*t. This is precisely the witness in `Gap`. Conversely every such witness implies the strict inequality. The theorem gives U^t N^r <= N^t eventually for each test, also covering r=0. With P=U/N this says that log(P)/log(N) is eventually at most -r/t. Testing every such rational and zero expresses the desired limsup bound. Each test has its own eventual threshold.

## Real limit and matching fixed tests

The rational tests above remain independent statements. The Mathlib proof of the real limit starts from `uniformCount`. For fixed precision T it takes logarithms and uses the bounded range [-1,0] for the normalized log success. Let T increase only after the upper limit over instances. The result `QGT.Rate.adaptiveStrongConverse` uses base-two logarithms and Nat.choose.

The namespace `QGT.Design` gives the matching proof. All matrices are functions from row indices to subsets of a finite population. Each observation contains ordinary integer intersection counts.

1. `shell` counts candidates with j exchanges. `rowCount` counts equal-answer rows by flipping the second support's exclusive bits. `equalRows` takes the q-fold product, and `meanIdentity` sums the exact expectation in (10), including the truth.
2. `share_tangent` and `share_sum` prove the convexity bound in (11) algebraically. `decode_exists` chooses at most L supports in each fiber, including empty fibers. Summing over all inputs and all matrices in the opposite order yields `finiteAchievability`.
3. `half_p`, `square_p`, `total_coeff` and `raw_estimate` split the mean competitor count at k/(ln k)^3. For larger exchanges, the square bound gives the desired leading term. For smaller exchanges the elementary count n^(3j) absorbs the number of summands. See Section A.5 of the companion for the explicit error.
4. `realized` injects correctly decoded supports into successful binary words in the converse model. Queries use only the length of the prior history. `fixed_exists` and `fixed_upper` sandwich the recovered fraction between the finite lower bound and the optimal adaptive success.
5. `sharpExponent` proves the limit for the optimum and an attaining sequence. The upper bound uses the discrete converse. The lower bound controls the log of a sum of three terms by the largest log plus log 3. No positive lower bound on c is needed.
6. `reliable` controls the excess mean divided by L directly, proving success tends to one strictly above the threshold.

See the [expanded audit](../verification/formal-audit.md) for separate proofs of symmetry, zero-error bounds and the corollaries.

## A finite comparison in Section 3.2

For s <= u <= n/2, `exchangeMono` proves that binom(s,j) binom(n-s,j) is at most binom(u,j) binom(n-u,j) for all j. The proof uses Pascal recurrence and cross multiplication, including for vanishing coefficients. The theorem `uniformBlock` sums from j=1 through any J against arbitrary natural weights w(j). Take J=n. For Q rows, multiplying all collision weights by the same factor 4^(nQ) gives w(j) = (binom(2j,j) 4^(n-j))^Q. This yields the comparison of the expected competitor counts in Lemma 3. The file PartialRecovery.lean supplies the concentration estimates, common design and full limit of Corollary 2.

## Authorship and scope

OpenAI Codex (GPT-6) developed this discrete derivation, generated this note and wrote the Lean source, using the supplied problem and mathematical arguments. Section 2 of the accompanying manuscript uses a separate relative-entropy and packing proof. The source checks concern only the formal statements shown above. No external review or priority claim is implied.
