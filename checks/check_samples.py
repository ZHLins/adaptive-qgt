"""Finite checks for Two-Sample Converses for Batched Quantitative Group Testing.

Entropy identities use products of integer counts, with no rounding. A
separate without-replacement inequality is evaluated in floating point.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, log2, prod


def splits(s):
    for a in range(s + 1):
        for b in range(s - a + 1):
            yield a, b


@lru_cache(None)
def mass_product(masses):
    return prod(c**c for c in masses)


def entropy_code(samples):
    """Return 2^(N H(samples)) exactly for N equiprobable outcomes."""
    counts = Counter(samples)
    n = counts.total()
    return Fraction(n**n, mass_product(tuple(sorted(counts.values()))))


def scale_code(code, s, k, size):
    """Rescale an entropy code to represent size^k times the entropy."""
    return code ** (size ** (k - s))


def bin_weight(k, r, s):
    return comb(k, s) * r**s * (1-r)**(k-s)


def mixture_weights(k, block_prob, p):
    """Coefficients of f(s) in the average fixed-size-list difference."""
    weights = [Fraction() for _ in range(k + 1)]
    for s in range(k + 1):
        for a, b in splits(s):
            w = (bin_weight(k, block_prob, s) * comb(s, a)
                 * comb(s-a, b) * p**(a+b) * (1-2*p)**(s-a-b))
            weights[s-a] += w
            weights[s-b] += w
            weights[s] -= w
            weights[s-a-b] -= w
    for i, weight in enumerate(weights):
        assert weight == (2 * bin_weight(k, block_prob*(1-p), i)
                          - bin_weight(k, block_prob, i)
                          - bin_weight(k, block_prob*(1-2*p), i))


def check_records(k=4, size=4):
    """Compare direct conditional information with four sum entropies."""
    draws = [list(product(range(size), repeat=s)) for s in range(k + 1)]
    total = cases = positive = 0
    for matrix in product(list(product((0, 1), repeat=2)), repeat=size):
        codes = []
        total += 1
        for s, labels in enumerate(draws):
            sums = [(sum(matrix[i][0] for i in xs),
                     sum(matrix[i][1] for i in xs)) for xs in labels]
            y = entropy_code(sums)
            codes.append(scale_code(y, s, k, size))
            if s >= 2:
                assert codes[s-1]**2 >= codes[s] * codes[s-2]
            # The lists consist of sites, including sites with equal columns.
            for a, b in splits(s):
                cases += 1
                ay = entropy_code((xs[:a], z) for xs, z in zip(labels, sums))
                by = entropy_code((xs[a:a+b], z) for xs, z in zip(labels, sums))
                aby = entropy_code((xs[:a+b], z) for xs, z in zip(labels, sums))
                direct = scale_code(ay*by/(y*aby), s, k, size)
                diff = codes[s-a] * codes[s-b] / (codes[s] * codes[s-a-b])
                assert direct == diff and direct >= 1
                positive += direct > 1
    print(f"binary 2 x {size} matrices = {total}")
    print(f"conditional information identities = {cases}, positive = {positive}")


def check_sampling(n=8, k=3, m=2):
    """Test the site bound on a nonuniform success event and all pool sizes."""
    sites = range(n)
    masks = list(combinations(sites, m))
    supports = list(combinations(sites, k))
    chosen = [set(x) for x in supports if 0 in x or sum(x) % 3 == 1]
    transcript = [len(x & {1, 2, 3, 4}) for x in chosen]

    def entropy(data):
        code = entropy_code(data)
        return (log2(code.numerator) - log2(code.denominator)) / len(chosen)

    def joint(mask):
        return entropy((t, tuple(i in x for i in mask))
                       for x, t in zip(chosen, transcript))

    h_t = entropy(transcript)
    info = []
    h = {a: joint(a) for a in masks}
    for a in masks:
        for b in masks:
            if set(a).isdisjoint(b):
                info.append(h[a] + h[b] - joint(a+b) - h_t)
    prob = k/n
    h_star = -n * (prob*log2(prob)+(1-prob)*log2(1-prob))
    bound = m/(n-m) * (h_star-log2(len(chosen))+h_t)
    assert 0 <= sum(info)/len(info) <= bound + 1e-12
    for hits in range(k+1):
        sq = sum((Fraction(n*sum(i < hits for i in a), m)-hits)**2
                 for a in masks)/len(masks)
        assert sq == Fraction(hits*(n-hits)*(n-m), m*(n-1))
        assert sq <= Fraction(k*n, m)
    print(f"disjoint site-mask pairs = {len(info)}")
    print(f"site sample information = {sum(info)/len(info):.8f} <= {bound:.8f} bits")


def check_coupling(n=4, k=2):
    """Verify the replacement rule on all ordered independent inputs."""
    out = Counter()
    changes = Fraction()

    def branch(draws, kept, prob):
        nonlocal changes
        if not draws:
            out[kept] += prob
            return
        x = draws[0]
        if x in kept:
            changes += prob
            for y in range(n):
                if y not in kept:
                    branch(draws[1:], kept+(y,), prob/(n-len(kept)))
        else:
            branch(draws[1:], kept+(x,), prob)

    for w in product(range(n), repeat=k):
        branch(w, (), Fraction(1, n**k))
    count = factorial(n)//factorial(n-k)
    assert len(out) == count and set(out.values()) == {Fraction(1, count)}
    assert changes == Fraction(comb(k, 2), n)
    print(f"replacement coupling n={n}, k={k}, expected edits = {changes}")


def check_collision(size=4, length=4):
    """Enumerate differences, including repeated sites and zero columns."""
    hist = {tuple(x.count(i) for i in range(size))
            for x in product(range(size), repeat=length)}
    diffs = {tuple(x-y for x, y in zip(a, b)) for a in hist for b in hist}
    rows = list(product((0, 1), repeat=size))
    tight = 0
    for delta in diffs:
        r = sum(d != 0 for d in delta)
        hits = sum(sum(a*b for a, b in zip(row, delta)) == 0 for row in rows)
        cap = 2**(size-r) * comb(r, r//2)
        assert hits <= cap
        tight += hits == cap
    print(f"multiplicity differences = {len(diffs)}, tight antichain bounds = {tight}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python's -O option.")
    check_records()
    for k, b, d in product(range(2, 9), (1, 2, 3, 8), (4, 5, 10)):
        mixture_weights(k, Fraction(b, 8), Fraction(1, d))
    print("exact binomial mixture identities = 84")
    check_sampling()
    check_coupling()
    check_coupling(9, 3)

    check_collision()
