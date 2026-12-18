"""Finite enumeration for the integer observation and translation lemmas."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2, log


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def sum_histogram(columns, width):
    counts = Counter({(0,) * width: 1})
    for column in columns:
        shifted = Counter({add(value, column): mass for value, mass in counts.items()})
        counts.update(shifted)
    assert counts.total() == 2 ** len(columns)
    return counts


def tv(left, right):
    assert left.total() == right.total()
    return Fraction(sum(abs(left[v] - right[v]) for v in left.keys() | right.keys()),
                    2 * left.total())


def shift_cost(histogram, vectors):
    return sum(tv(histogram, Counter({add(z, v): count for z, count in histogram.items()}))
               for v in vectors) / len(vectors)


def entropy(histogram):
    total = histogram.total()
    return sum(count / total * log2(total / count) for count in histogram.values())


def check_entropy_increments(width, maximum):
    """Average over all ordered binary matrices of each indicated size."""
    vectors = list(product((0, 1), repeat=width))
    previous_entropy = 0.0
    previous_increment = float("inf")
    previous_translation = 0.0
    for size in range(1, maximum + 1):
        entropy_sum = 0.0
        tv_sum = Fraction()
        for columns in product(vectors, repeat=size):
            hist = sum_histogram(columns, width)
            entropy_sum += entropy(hist)
            tv_sum += shift_cost(hist, vectors)
        number = len(vectors) ** size
        average = entropy_sum / number
        increment = average - previous_entropy
        assert -1e-10 <= increment <= previous_increment + 1e-10
        if size > 1:
            assert previous_translation**2 <= 2 * log(2) * increment + 1e-10
        previous_entropy = average
        previous_increment = increment
        previous_translation = float(tv_sum / number)
    print(f"w={width}, M=1..{maximum}: averaged entropy increments and shift bounds pass")


def check_observations(width, columns):
    """Enumerate all primary words and weighted triples of auxiliary sums."""
    vectors = list(product((0, 1), repeat=width))
    hist = sum_histogram(columns, width)
    observations = [Counter(), Counter()]
    for anchor, tail in product((0, 1), vectors):
        primary = tuple(anchor + b for b in tail)
        for (x, cx), (y, cy), (z, cz) in product(hist.items(), repeat=3):
            first = add(add(primary, x), y)
            second = add(x, z)
            third = add(y, z)
            parity = tuple((a - b - c) % 2 for a, b, c in zip(first, second, third))
            assert parity == tuple(anchor ^ bit for bit in tail)
            hits = int(anchor == 0) + sum(bit == r for bit, r in zip(tail, parity))
            assert hits == (width + 1) * (1 - anchor)
            observations[anchor][first, second, third] += cx * cy * cz
    left, right = observations
    assert left.total() == right.total() == 2 ** (width + 3 * len(columns))
    keys = left.keys() | right.keys()
    total_mass = left.total() + right.total()
    posterior = sum(Fraction(left[k] + right[k], total_mass)
                    * Fraction(abs(left[k] - right[k]), left[k] + right[k]) for k in keys)
    assert posterior == tv(left, right)
    assert posterior <= 3 * shift_cost(hist, vectors)
    print(f"w={width}, M={len(columns)}: {2 * left.total()} inputs, "
          f"{len(keys)} observations, mean posterior bias {posterior}")


if __name__ == "__main__":
    check_entropy_increments(1, 6)
    check_entropy_increments(2, 4)
    check_entropy_increments(3, 3)
    check_observations(1, [(1,)] * 8)
    check_observations(1, [(1,)] * 40)
    check_observations(2, [(0, 1), (1, 0), (1, 1), (1, 1)])
    check_observations(3, [(1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)])
