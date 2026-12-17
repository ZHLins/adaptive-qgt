# Further checks on Proposition 1

This note gives a second counting argument for positive list rate. It shares the column anti-concentration lemma and the adaptive converse with the paper. GrowingLists.lean verifies the moment inequality and Proposition 1. The formal proof uses a recursion on counts of separated tuples, given in companion Section A.10. The direct scan below is an alternative derivation.

## A moment bound for arbitrary fibers

Use the paper's notation, in particular $N=\binom nk$, $H=\log_2 N$ and $\ell=\log_2 k$. For any fixed integer $r\ge1$, choose $D\ge r$ and put $b=\lfloor D/r\rfloor$ and $V=\sum_{i=0}^D\binom ni$. Draw $T$ independent fair binary rows. For each answer string $y$ write $M_y$ for its fiber size. Then

$$
\mathbb E\sum_y M_y^{r+1}
\le N\big(2^r V+N b^{-T/2}\big)^r .
$$

The sum counts ordered tuples **with replacement**. Scan each deterministic tuple from left to right, accepting the first point. Accept a later point precisely when its distance from the binary affine span of the accepted points exceeds $D$. The scan uses no test results.

If there are $j$ later acceptances, there are at most $\binom rj$ patterns of positions, at most $N^{j+1}$ choices for the accepted points, and at most $2^r V$ choices at each rejection. Every rejected point lies near the span as it stood at that step. Repetitions require no adjustment. For $j\ge1$, the accepted tuple has at least $\lfloor D/j\rfloor\ge b$ disjoint real column bases in its difference matrix by Lemma 5. A collision of the whole tuple implies a collision of those accepted points. By Lemma 4 the probability of the latter event is at most $b^{-jT/2}$. For $j=0$ use one. Summing over $j$ gives the displayed inequality. There is no conditioning on the random fibers in this enumeration.

If $\lambda>0$ and $c>2(1-\lambda)$, put $T=\lceil cH/\ell\rceil$, $D=\lfloor k/\ell^2\rfloor$. For fixed $r$, we have $\log_2 V=o(H)$ and $\log_2 b/\ell\to1$ uniformly for $n\ge2k$. By Markov's inequality,

$$
\limsup\frac1H\log_2\Pr\{\max_y M_y>L\}
\le 1-\lambda+r\big(\max(0,1-c/2)-\lambda\big).
$$

Use the convention $\log 0=-\infty$. The coefficient of $r$ is negative. Choose $r$ first, large enough to make the right side negative, then send $k$ to infinity. This includes $\lambda=1$ for every $c>0$ and requires no lower bound on $1-\lambda$. The rate conclusion follows by taking the infimum over $c$. This moment calculation charges the fully repeated tuples even when they cause no decoding failure, so its fixed-order bound alone cannot handle $\lambda=0$.

## The subexponential endpoint

For $\lambda=0$, write $c=2+\epsilon$ with fixed $\epsilon>0$, choose an integer $r>2/\epsilon$, and put $D=\lfloor k/100\rfloor$. On the event of no short signed collision every fiber has minimum Hamming distance greater than $2D$. If it has more than $2^{r-1}$ members, after $j+1$ choices with $j<r$ the affine span has at most $2^j$ points. Their radius-$D$ balls cover at most $2^j$ members of the fiber, so a separated tuple of length $r+1$ exists. Its expected count over the original random matrix is at most $2^{(1-r\epsilon/2+o(1))H}$. Adding the unconditional probability of a short collision from Lemma 2 gives $o(1)$. The two events need not be independent. For this fixed $\epsilon$, eventually $L\ge2^{r-1}$ even along a nonmonotone diverging sequence. Only now may we take the infimum over $\epsilon>0$.

For the lower bound one may also apply Lemma 1 directly. On any subsequence where the adaptive normalized cost tends to a finite $c$, zero error gives $N\le L2^{B(q)}$ and $N\le L(k+1)^q$. The first inequality for $c>0$ and the second for $c=0$ imply $1\le\lambda+c/2$. The normalized nonadaptive cost is at least the adaptive cost. This proves the lower bound including both endpoints.

## A trap at four points

Take $x_i$ to be the length-32 truth table of the linear form with binary coefficient vector $16+i$ on $\mathbb F_2^5$, for $0\le i<16$. Each has weight 16. All pairwise distances between distinct words are 16. But $x_0+x_1+x_2+x_3=0$ over $\mathbb F_2$, so these four points lie in a binary affine plane. They cannot form a separated quadruple at any nonnegative radius. For three points the binary affine span of the first two consists of those two points, so pairwise separation suffices. This example does not violate Lemma 5, whose size inequality is strict.

Run python checks/quadruples.py at the repository root. For $r=3,D=6$ it computes the separated quadruple count in every subfamily of the 16 words by a subset sum transform. Adding either 01 or 10 to each word gives 32 words of weight 17 in length 34. A ball of radius 6 meets at most one two-word cluster. For this test one can use the bound two on the intersection of a ball with the family in place of the ambient volume. The script also computes the maximum atom of each difference profile by exact convolution, checks the count bound for an entire layer with $n=17,k=8,D=3$, and checks the fourth-moment tail comparison on all two-row designs at $n=6,k=3$. These are finite diagnostics. The proof above supplies the asymptotic argument.
