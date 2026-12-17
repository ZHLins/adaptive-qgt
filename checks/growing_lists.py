"""Finite checks for Proposition 1. Standard library only. Run without -O."""
from itertools import combinations
from math import comb


def check(n: int, d: int) -> None:
    k, r = n // 2, 2
    inputs = [sum(1 << i for i in s) for s in combinations(range(n), k)]
    N = len(inputs)
    V = sum(comb(n, j) for j in range(d + 1))
    b = d // r
    # Over F_2 the affine span of two different vectors consists of just
    # those two vectors. For r=2 the three pairwise distances must exceed d.
    # Bit j of far[i] encodes whether input j is far from input i.
    far = [sum(1 << j for j, y in enumerate(inputs) if (x ^ y).bit_count() > d)
           for x in inputs]
    edges = [(i, j, far[i] & far[j]) for i in range(N) for j in range(i)
             if (far[i] >> j) & 1]
    # Each edge is listed once. Both endpoint orders allow the same third words.
    ordered = 2 * sum(mask.bit_count() for i, j, mask in edges)
    assert ordered > 0
    total = heavy = cases = 0
    # All rows of a fixed weight are equivalent under coordinate permutations.
    for s0 in range(n + 1):
        row, mult = (1 << s0) - 1, comb(n, s0)
        bins = [0] * (k + 1)
        answers = [(row & x).bit_count() for x in inputs]
        for i, y in enumerate(answers):
            bins[y] |= 1 << i
        z = [0] * (k + 1)
        for i, j, mask in edges:
            y = answers[i]
            if answers[j] == y:
                z[y] += 2 * (mask & bins[y]).bit_count()
        for mask, t in zip(bins, z):
            m = mask.bit_count()
            if not m:
                continue
            cases += mult
            # At each extension remove the union of at most 2^j balls.
            assert t >= m * max(0, m - V) * max(0, m - 2 * V)
            if m > 2**r * V:
                heavy += mult
                assert (2**r) * t >= m**(r + 1)
        total += mult * sum(z)
    # One fair row. Check the individual tuple bound by exhaustive sum
    # over all marked triples up to permutations of the n coordinates.
    types = set()
    # Permute coordinates to send one member of any triple to inputs[0].
    for i, j, mask in edges:
        if j != 0:
            continue
        while mask:
            h = (mask & - mask).bit_length() - 1
            mask &= mask - 1
            x, y, z = inputs[i], inputs[j], inputs[h]
            # Record the multiplicities of the eight column patterns.
            s = [0] * 8
            for a in range(n):
                s[((x >> a) & 1) + 2 * ((y >> a) & 1) + 4 * ((z >> a) & 1)] += 1
            types.add(tuple(s))
    for s in types:
        cols = [v for v, m in enumerate(s) for _ in range(m)]
        x, y, z = [sum(1 << i for i, t in enumerate(cols) if t & (1 << j)) for j in range(3)]
        hits = sum((x & u).bit_count() == (y & u).bit_count() == (z & u).bit_count()
                   for u in range(1 << n))
        assert hits * b <= 1 << n
    assert total * b <= ordered * (1 << n)
    if d == 2:
        assert heavy > (2 if n == 12 else 0)
        for L in range(4 * V, N):
            # Repeat only the size calculation to check the Markov bound.
            bad = sum(comb(n, s) for s in range(n + 1)
                      if max(comb(s, j) * comb(n - s, k - j) for j in range(k + 1)) > L)
            assert bad * L**3 <= 4 * total
    print(f"n={n} k={k} r={r} D={d} b={b} row_types={n + 1} rows={1 << n} nonempty_fibers={cases}")
    print(f"tuples={ordered} types={len(types)} sum_Z={total} fibers_above_4V={heavy}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for n in (10, 12):
        for d in (2, 4):
            check(n, d)
    print("All finite checks passed.")
