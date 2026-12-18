"""Exact finite checks for the cycle conditioning in Appendix G of the two-batch paper."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def vertex_totals(edges, w):
    counts = Counter(edges)
    return tuple(counts[(j - 1) % (2 * w)] + counts[j] for j in range(2 * w))


def check_fibers(w):
    # Enumerate edge multisets, weighting each by its number of ordered lifts.
    by_parity = Counter()
    total = 0
    factorial_w = factorial(w)
    for edges in combinations_with_replacement(range(2 * w), w):
        multiplicity = factorial_w // prod(factorial(a) for a in Counter(edges).values())
        total += multiplicity
        margins = vertex_totals(edges, w)
        assert sum(margins[::2]) == sum(margins[1::2]) == w
        assert margins[-2] == w - sum(margins[:-2:2])
        assert margins[-1] == w - sum(margins[1:-2:2])
        if min(margins) == max(margins) == 1:
            parity = edges[0] % 2
            assert tuple(range(parity, 2 * w, 2)) == edges
            by_parity[parity] += multiplicity

    assert total == (2 * w) ** w
    assert by_parity == Counter({0: factorial_w, 1: factorial_w})
    probability = Fraction(sum(by_parity.values()), total)
    print(f"w={w}: matching probability {probability}, variance ratio {w}")


def check_conditional_signs(w, coordinates, copies):
    # Distinct physical sites may carry the same tuple of edge labels.
    tuples = list(product(range(2 * w), repeat=coordinates))
    sites = tuples * copies
    fibers = defaultdict(Counter)
    for support in combinations(range(len(sites)), w):
        edge_vectors = tuple(zip(*(sites[i] for i in support)))
        history = tuple(vertex_totals(edges, w) for edges in edge_vectors)
        matching = [d for d, margins in enumerate(history) if all(v == 1 for v in margins)]
        if matching:
            signs = tuple(edge_vectors[d][0] % 2 for d in matching)
            fibers[history][signs] += 1

    assert fibers
    for counts in fibers.values():
        length = len(next(iter(counts)))
        assert len(counts) == 2**length
        assert len(set(counts.values())) == 1
    all_match = ((1,) * (2 * w),) * coordinates
    assert len(fibers[all_match]) == 2**coordinates
    print(f"w={w}, coordinates={coordinates}, copies={copies}: "
          f"{len(fibers)} conditional orientation laws exactly uniform")


if __name__ == "__main__":
    for weight in range(2, 8):
        check_fibers(weight)
    check_conditional_signs(w=2, coordinates=3, copies=2)
    check_conditional_signs(w=3, coordinates=2, copies=2)
    check_conditional_signs(w=4, coordinates=2, copies=1)
