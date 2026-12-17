"""Finite cross-checks for growing lists. Python 3.10+, no external packages."""
from itertools import combinations, product
from math import comb, prod, factorial
from fractions import Fraction
from collections import defaultdict


def independent_four(a, b, c, d, D):
    # All seven nonzero combinations, independent of the order of the vertices.
    return min(x.bit_count() for x in
               (a ^ b, a ^ c, a ^ d, b ^ c, b ^ d, c ^ d, a ^ b ^ c ^ d)) > D


def model(i):
    # A weight-16 linear form on F_2^5. Distinct words are 16 apart.
    return sum((((16 + i) & t).bit_count() % 2) << t for t in range(32))


def counts():
    """Count robust ordered quadruples for every subset of the base family."""
    words = [model(i) for i in range(16)]
    assert all(x.bit_count() == 16 for x in words)
    z = [0] * (1 << 16)
    for J in combinations(range(16), 4):
        if independent_four(*(words[i] for i in J), 6):
            z[sum(1 << i for i in J)] = factorial(4)
    # Subset zeta transform gives the ordered tuple count in every subfamily.
    for i in range(16):
        for j in range(1 << 16):
            if j & (1 << i):
                z[j] += z[j ^ (1 << i)]
    for j, v in enumerate(z):
        m = j.bit_count()
        if m > 4:
            assert v >= m * (m - 1) * (m - 2) * (m - 4) > 0
        # Two extensions of each base word with a final 01 or 10.
        # Every radius-6 ball meets at most one cluster of size two.
        if 2 * m >= 16:
            assert 16 * v >= (2 * m)**4 // 8
    assert z[-1] == 16 * 15 * 14 * 12
    assert z[15] == 0  # Four far-apart vertices in an affine plane.
    print("r=3, D=6: 65536 subfamilies, ordered base tuples", z[-1])
    return z[-1] * 16


def collision():
    """Compute the largest point mass by exact convolution of column types."""
    # Collapse columns into seven unsigned difference types. A negative
    # column can be made positive by complementing its random bit. The target
    # is half each row weight since all supports have equal weight.
    W = [(model(i) << 2) | e for i in range(16) for e in (1, 2)]
    groups = defaultdict(int)
    for a, b, c, d in combinations(W, 4):
        if not independent_four(a, b, c, d, 6):
            continue
        x, y, z = a ^ b, a ^ c, a ^ d
        h = tuple(((x if i & 1 else ~x) & (y if i & 2 else ~y) &
                 (z if i & 4 else ~z)).bit_count() for i in range(1, 8))
        assert min(h) >= 4  # in particular two disjoint sets of unit columns
        groups[h] += 24
    assert sum(groups.values()) == counts()
    worst = Fraction(0)
    for h in groups:
        ways = {(0, 0, 0):1}
        for i, m in enumerate(h, 1):
            nxt = defaultdict(int)
            for t, w in ways.items():
                for j in range(m + 1):
                    new = tuple(t[u] + j * ((i >> u) & 1) for u in range(3))
                    nxt[new] += comb(m, j) * w
            ways = nxt
        assert sum(ways.values()) == 2**sum(h)
        p = Fraction(max(ways.values()), 2**sum(h))
        assert p * p * 2**3 <= 1
        worst = max(worst, p)
    print("clustered family: 32 words, 34 items, ordered tuples",
          sum(groups.values()), "column profiles", len(groups), "max atom", worst)


def large_fiber():
    # Every item is queried, so the entire layer is one fiber. Count triples
    # exactly by distance, then use four whole-cube balls for the last vertex.
    n, k, D = 17, 8, 3
    M = comb(n, k)
    V = sum(comb(n, j) for j in range(D + 1))
    assert M - 1 >= 8 * V
    triples = 0
    for j in range(2, k + 1):
        sizes = (k - j, j, j, n - k - j)
        for a, b, c, d in product(*(range(t + 1) for t in sizes)):
            if a + b + c + d != k or max(a + b, a + c) > k - 2:
                continue
            triples += M * comb(k, j) * comb(n - k, j) * prod(
                comb(t, l) for t, l in zip(sizes, (a, b, c, d)))
    assert triples * (M - 4 * V) * 8 >= M**4
    print("full layer: n=17 k=8 D=3, M", M, "V", V, "ordered triples", triples,
          "quadruples at least", triples * (M - 4 * V))


def moments():
    # All ordered two-test designs, including repetitions and the empty test.
    W = [i for i in range(64) if i.bit_count() == 3]
    hist = defaultdict(int)
    for s, t in product(range(64), repeat=2):
        sets = defaultdict(list)
        for x in W:
            sets[((s & x).bit_count(), (t & x).bit_count())].append(x)
        hist[tuple(sorted(map(len, sets.values())))] += 1
    fourth = sum(f * sum(m**4 for m in h) for h, f in hist.items())
    for L in range(1, len(W)):
        bad = sum(f for h, f in hist.items() if max(h) > L)
        assert bad * (L + 1)**4 <= fourth
    print("4096 two-row designs: mean fourth power sum", Fraction(fourth, 4096))
    # For b=2s+1 the group-algebra proof needs p_s^2 <= 1/(2s+1).
    for s in range(501):
        assert comb(2 * s, s)**2 * (2 * s + 1) <= 16**s
    print("Odd-block coefficient checks passed for s=0,...,500.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    collision()
    large_fiber()
    moments()
