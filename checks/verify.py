"""Reproduce the finite checks. Python 3.10+, standard library, CPU only."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, log, log2, pi, e, ceil


def supports(n, k):
    """Represent each k-set by an n-bit integer, with item 1 in the low bit."""
    return tuple(x for x in range(1 << n) if x.bit_count() == k)


def count(x, s):
    return (x & s).bit_count()


def collision(j):
    return F(comb(2 * j, j), 4**j)


def expected_competitors(n, k, q):
    """Expected number of other supports with the same q answers."""
    # Each one-row collision probability has denominator 4**j. Sum the
    # q-row terms over a single denominator, reducing the fraction once.
    numerator = sum((comb(k, j) * comb(n - k, j) * comb(2 * j, j)**q) << (2 * (k - j) * q)
                  for j in range(1, k + 1))
    return F(numerator, 1 << (2 * k * q))


def leaf_bits(n, k, q):
    if not q:
        return 0
    return min(log2(comb(n, k)), q * log2(k + 1),
               q / 2 * log2(2 * pi * e * (k * k * log(n / k) / (2 * q) + 1 / 12)))


def brute(n, k, q, L):
    """Count successes for optimal fixed tests and optimal adaptive tests."""
    xs = supports(n, k)
    # Complement queries are equivalent because k is known.
    rows = range(1 << (n - 1))

    @lru_cache(None)
    def best(group, t):
        if not t or len(group) <= L:
            return min(len(group), L)
        value = 0
        for s in rows:
            split = {}
            for x in group:
                split.setdefault(count(x, s), []).append(x)
            value = max(value, sum(best(tuple(g), t - 1) for g in split.values()))
            if value == len(group):
                break
        return value

    adaptive = best(xs, q)

    def fixed_success(tests):
        fibers = Counter(tuple(count(x, s) for s in tests) for x in xs)
        return sum(min(L, size) for size in fibers.values())

    static = max(fixed_success(tests) for tests in combinations(rows, q))
    assert F(L, L + expected_competitors(n, k, q)) <= F(static, len(xs)) <= F(adaptive, len(xs))
    assert log2(adaptive / L) <= leaf_bits(n, k, q) + 1e-10
    return static, adaptive, len(xs)


def matrix_average():
    n, k, q = 5, 2, 3
    xs = supports(n, k)
    total = 0
    for tests in product(range(1 << n), repeat=q):
        total += sum(all(count(x, s) == count(xs[0], s) for s in tests) for x in xs)
    mean = F(total, 2**(n * q))
    assert mean == 1 + expected_competitors(n, k, q) == F(977, 512)
    print("Mean fiber size over all 5-item, 3-row matrices, k=2:", mean)


def check_paths():
    n, k = 5, 2
    # All ordered query sequences through depth three, including boundary cases.
    # Each feasible adaptive path has some such realized sequence.
    def rec(xs, p, energy, depth):
        assert energy <= k * k * log(n / k) / 2 + 1.e-11
        if depth == 3:
            return 1
        nodes = 0
        for s in range(1 << n):
            b = sum(p[i] for i in range(n) if s >> i & 1)
            for y in set(count(x, s) for x in xs):
                a = F(y, k)
                if b in (0, 1):
                    assert a == b
                    post = p
                else:
                    post = [v * (a / b if s >> i & 1 else (1 - a) / (1 - b)) for i, v in enumerate(p)]
                assert sum(post) == 1
                child = [x for x in xs if count(x, s) == y]
                assert all(post[i] > 0 for i in range(n) if any(x >> i & 1 for x in child))
                nodes += rec(child, post, energy + (y - k * b)**2, depth + 1)
        return nodes
    paths = rec(supports(n, k), [F(1, n)] * n, 0, 0)
    assert paths == 217048
    print("Feasible (row sequence, transcript) pairs:", paths)


def check_fibers():
    # Exhaust separated pairs, triples and quadruples of weight 2 on 5 items with distance > 2D.
    # Larger examples exercise additional distance thresholds.
    def verify(xs, n, D, r):
        assert all((x ^ y).bit_count() > 2 * D for x, y in combinations(xs, 2))
        base = xs[0]
        span = {0}
        diff = []
        for x in xs:
            z = x ^ base
            if min((z ^ w).bit_count() for w in span) > D:
                diff.append(z)
                span |= {z ^ w for w in span}
            if len(diff) == r:
                break
        if len(diff) < r:
            assert len(xs) <= 2**(r - 1)
            return 0
        assert min(z.bit_count() for z in span if z) > D
        # Greedy basis extraction over GF(2).
        # Before each extraction at most D columns have been removed.
        # Every nonzero row combination still has a nonzero coordinate.
        unused = set(range(n))
        for _ in range((D + 1) // r):
            B = {0}
            for i in sorted(unused):
                v = sum(((z >> i) & 1) << a for a, z in enumerate(diff))
                if v not in B:
                    B |= {v ^ u for u in B}
                    unused.remove(i)
                if len(B) == 2**r:
                    break
            assert len(B) == 2**r
        return 1
    num = 0
    for n, k, D in [(5, 2, 1), (8, 3, 1), (10, 5, 3)]:
        xs = supports(n, k)
        for m in (2, 3, 4):
            def extend(group, remaining):
                if len(group) == m:
                    return verify(group, n, D, 2)
                return sum(extend(group + [x], [y for y in remaining[i + 1:]
                             if (x ^ y).bit_count() > 2 * D]) for i, x in enumerate(remaining))
            num += extend([], list(xs))
    assert num == 52920
    print("Families reaching two independent differences:", num)
    # Independently force two bases in a separated 3-point family, D=4.
    assert verify([31, 31 << 5, 31 << 10], 15, 4, 2)


def atom_and_last():
    # Exact joint atom check for two disjoint integer bases in dimension two.
    cols = list(product((-1, 0, 1), repeat=2))
    bases = [(x, y) for x, y in product(cols, repeat=2) if x[0] * y[1] != x[1] * y[0]]
    worst = 0
    for u, v in product(bases, repeat=2):
        freq = Counter(tuple(sum(c[i] * b for c, b in zip(u + v, bits)) for i in range(2))
                     for bits in product((0, 1), repeat=4))
        worst = max(worst, max(freq.values()))
    assert F(worst, 16) <= F(1, 2)
    print("Largest joint atom over ordered basis pairs:", F(worst, 16))
    for u, v, z in product(range(6), range(6), range(-6, 7)):
        exact = sum(count(s, (1 << u) - 1) - (s >> u).bit_count() + z == 0 for s in range(1 << (u + v)))
        assert exact == (comb(u + v, v - z) if 0 <= v - z <= u + v else 0)


def report_bounds():
    """Evaluate the finite estimates at selected scales without building matrices."""
    print("ell  r  log2(b)  tuple_log_bound/H  last_pair_union")
    for ell in (256, 1024, 4096, 16384, 65536):
        k = 1 << ell
        g = log2(ell)
        r = ell // 4 - 4
        b = (k // 100) // r
        a = 1 + r * (1 - log2(b) / (ell - g - 12))
        last = 2**(log2(comb(1 << (r - 1), 2)) - 0.5 * log2(k // 100))
        assert a < 0 and last < 1 and log2(b) >= ell - g - 6
        print(ell, r, round(log2(b), 4), round(a, 5), round(last, 6))
    print("Finite success bounds, L=1. Exact rational lower, floating upper.")
    print(" n   k   q   log2 lower/H   log2 upper/H")
    for n, k in [(128, 64), (512, 64), (65536, 128), (2048, 512)]:
        H = log2(comb(n, k))
        for c in (1, 1.5, 2, 2.5):
            q = ceil(c * H / log2(k))
            z = 1 + expected_competitors(n, k, q)
            print(n, k, q, round((log2(z.denominator) - log2(z.numerator)) / H, 6),
                  round(leaf_bits(n, k, q) / H - 1, 6))


def partial_checks():
    """Finite checks for sparse partial recovery. No asymptotic inference."""
    completed = balls = 0
    for n in range(4, 13):
        for k in range(1, n // 2 + 1):
            population = set(range(n))
            inputs = [set(z) for z in combinations(range(n), k)]
            center = inputs[0]
            for d in range(k + 1):
                V = sum(comb(k, j) * comb(n - k, j) for j in range(d + 1))
                assert V == sum(len(x - center) <= d for x in inputs)
                balls += 1
            for m in range(1, n):
                block = set(range(m))
                for x in inputs:
                    correct = x & block
                    s = len(correct)
                    out = correct | set(range(m, m + k - s))
                    assert out <= population and len(out) == k and len(x - out) <= k - s
                    completed += 1
                assert sum(comb(m, s) * comb(n - m, k - s) for s in range(k + 1)) == len(inputs)
    print("Partial recovery: ball counts and block completions", balls, completed)


def uniform_checks():
    # Clear a common denominator for all local weights at the same m and Q.
    comparisons = 0
    for m in range(2, 31):
        for Q in range(5):
            w = [(comb(2 * j, j) * 4**(m - j))**Q for j in range(m + 1)]
            vals = [sum(comb(s, j) * comb(m - s, j) * w[j] for j in range(1, m + 1))
                  for s in range(m // 2 + 1)]
            for u, v in enumerate(vals):
                assert F(v, 4**(m * Q)) == expected_competitors(m, u, Q)
                for s in range(u + 1):
                    assert vals[s] <= v
                    comparisons += 1
    # Count ordered collisions directly, including zero and full local weights.
    m, Q = 6, 2
    groups = [supports(m, s) for s in range(m + 1)]
    totals = [0] * (m + 1)
    for a, b in product(range(1 << m), repeat=Q):
        for s, group in enumerate(groups):
            sizes = Counter((count(x, a), count(x, b)) for x in group)
            totals[s] += sum(z * (z - 1) for z in sizes.values())
    for s, total in enumerate(totals):
        assert F(total, comb(m, s) * 2**(m * Q)) == expected_competitors(m, s, Q)
    print("Uniform block comparisons:", comparisons,
          "| exact means for 4096 two-row matrices on 6 items, all 7 weights")


def item_mask(*items):
    """Convert the paper's one-based item numbers to a subset mask."""
    return sum(1 << (item - 1) for item in items)


def seven_transcript(x):
    """Section 6 and SevenQueries.lean use these three adaptive tests."""
    first = count(x, item_mask(1, 2, 3))
    second_query = (item_mask(4), item_mask(1, 4, 5), item_mask(1))[first]
    second = count(x, second_query)

    if first == 0:
        last_query = item_mask(5)
    elif first == 1 and second == 0:
        last_query = item_mask(2)
    elif first == 1 and second == 1:
        last_query = item_mask(2, 3, 4)
    else:
        last_query = 0  # Empty test pads a branch that has already stopped.
    return first, second, count(x, last_query)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    for n in range(2, 14):
        for k in range(1, n // 2 + 1):
            for q in range(5):
                direct = sum(
                    comb(k, j) * comb(n - k, j) * collision(j)**q
                    for j in range(1, k + 1)
                )
                assert expected_competitors(n, k, q) == direct
    print("n k q L | static adaptive total (success counts)")
    for n, k in [(4, 2), (5, 2), (6, 3)]:
        for q, L in product(range(4), (1, 2)):
            print(n, k, q, L, "|", *brute(n, k, q, L))
    result = brute(7, 2, 3, 2)
    print("7 2 3 2 |", *result)
    assert result == (20, 21, 21)
    answers = [seven_transcript(x) for x in supports(7, 2)]
    assert max(Counter(answers).values()) == 2
    matrix_average()
    check_paths()
    check_fibers()
    atom_and_last()
    report_bounds()
    partial_checks()
    uniform_checks()
    print("All checks passed.")


if __name__ == "__main__":
    main()
