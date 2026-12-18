"""Finite checks for the exterior-power and signed-mask constructions.

Run with Python 3.10+ and assertions enabled. All comparisons use integers.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random


def rank(vectors):
    """Gaussian elimination over F2 on bit-packed rows."""
    pivots = {}
    for value in vectors:
        while value:
            k = value.bit_length()
            if k not in pivots:
                pivots[k] = value
                break
            value ^= pivots[k]
    return len(pivots)


def wedge(columns, subsets):
    # Each Pluecker coordinate is a determinant over F2.
    return sum(1 << b for b, sub in enumerate(subsets)
               if rank(v & sum(1 << i for i in sub) for v in columns) == len(sub))


def check_restriction(columns, r, w):
    s = len(columns)
    subsets = list(combinations(range(r), w - 1))
    t = len(subsets)
    equations, representatives = [], {}
    # Construct the actual check rows in the original coordinates.
    for a in range(r):
        for j, sub in enumerate(subsets):
            row = sum(1 << (i*t+j) for i, v in enumerate(columns) if v >> a & 1)
            if a in sub:
                equations.append(row)
            else:
                key = tuple(sorted(sub+(a,)))
                if key in representatives:
                    equations.append(row ^ representatives[key])
                else:
                    representatives[key] = row
    assert len(equations) <= r*t
    assert s*t - rank(equations) == comb(s, w)

    # Independently construct the proposed fiber directions from minors.
    generators = []
    local = [[] for _ in range(s)]
    for edge in combinations(range(s), w):
        word = 0
        for i in edge:
            coefficient = wedge([columns[a] for a in edge if a != i], subsets)
            word |= coefficient << (i*t)
            local[i].append(coefficient)
        assert all((row & word).bit_count() % 2 == 0 for row in equations)
        generators.append(word)
    assert rank(generators) == len(generators)
    # Local independence means a linear decoder for each incident parameter.
    assert all(rank(words) == len(words) == comb(s-1, w-1) for words in local)


def check_wedges():
    count = 0
    for r in range(2, 5):
        for s in range(r + 1):
            for cols in combinations(range(1, 1 << r), s):
                if rank(cols) != s:
                    continue
                for w in range(2, r+1):
                    check_restriction(cols, r, w)
                    count += 1
    print(f"All {count} independent unordered column-set and width cases for 2 <= r <= 4 passed.")
    rng = Random(173)
    for _ in range(120):
        r = rng.choice((5, 6, 7, 8))
        s = rng.randint(2, r)
        cols = []
        while len(cols) < s:
            x = rng.randrange(1, 1 << r)
            if rank(cols + [x]) > len(cols):
                cols.append(x)
        check_restriction(cols, r, rng.randint(2, min(5, s)))
    print("120 seeded higher-dimensional restrictions through r = 8 passed.")


def check_sampling():
    count = 0
    for s in range(2, 9):
        for w in range(2, s+1):
            counts = Counter()
            for perm in permutations(range(s)):
                for start in range(0, s-w+1, w):
                    counts[tuple(sorted(perm[start:start+w]))] += 1
                count += 1
            assert len(counts) == comb(s, w)
            assert all(n * comb(s, w) == factorial(s)*(s//w) for n in counts.values())
    print(f"{count} permutation and width cases satisfy the disjoint sampling formula.")


def tensor(a, b):
    return [[x*y for x in row for y in sub] for row in a for sub in b]


def transpose(a):
    return list(zip(*a))


def mv(a, x):
    return [sum(y*z for y, z in zip(row, x, strict=True)) for row in a]


def norm2(v):
    return sum(x*x for x in v)


def check_signed():
    for logj in (1, 2, 3):
        q = [[1]]
        for _ in range(logj):
            q = tensor(q, [[1, 1], [1, -1]])
        j = len(q)
        basis = [[int(i == k) for k in range(j)] for i in range(j)]
        a = [x+y for x, y in zip(q, basis)]
        b = tensor(a, a)
        for i, row in enumerate(b):
            assert mv(b, row) == [(j+1)**2 * int(i == k) for k in range(j*j)]
            # A negative coefficient is a zero-site query followed by subtraction.
            x = [(i+k+k//3) % 2 for k in range(len(row))]
            physical = sum(bit == (sign == 1) for bit, sign in zip(x, row) if sign)
            assert physical - row.count(-1) == sum(t*v for t, v in zip(row, x))
        for z in product((-1, 0, 1), repeat=j):
            x = [(j+3*i) % 5 - 2 for i in range(j)]
            y = [a-b for a, b in zip(z, mv(q, x))]
            v = [(j+1)*a-b for a, b in zip(x, mv(transpose(q), z))]
            assert (j+1)*(norm2(x)+norm2(y)) == norm2(z)+norm2(v)
    for f, x, y, z in product(range(7), repeat=4):
        ans = (f+x+y, x+z, y+z)
        mask = f//2
        a, b, c = x+mask, y+mask, z-mask
        assert ans == (f%2+a+b, a+c, b+c)
        assert (ans[0]-ans[1]-ans[2]) % 2 == f % 2
    print("Tensor Gram matrices, signed pooling, square completion and triple shifts passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    check_wedges()
    check_sampling()
    check_signed()
