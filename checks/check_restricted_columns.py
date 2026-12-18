"""Exact checks for random restrictions, posterior covariances and count masks."""

from collections import Counter
from fractions import Fraction
from itertools import product


def kernel(rows, subset, width):
    return [word for word in range(1 << width)
            if word & ~subset == 0
            and all((word & row).bit_count() % 2 == 0 for row in rows)]


def class_data(words, width):
    counts = Counter()
    for column in range(width):
        signature = tuple((word >> column) & 1 for word in words)
        if any(signature):
            counts[signature] += 1
    return sum(counts.values()), sum(size**2 for size in counts.values())


def check_matrix(rows, width):
    masks = range(1 << width)
    stats = [class_data(kernel(rows, mask, width), width) for mask in masks]
    for mask, (ambiguous, squares) in enumerate(stats):
        drop = sum(ambiguous - stats[mask ^ (1 << col)][0]
                   for col in range(width) if mask & (1 << col))
        assert drop == squares
    for numerator, denominator in [(1, 2), (1, 3), (2, 3)]:
        raw_f = raw_product = raw_squares = 0
        for mask, (ambiguous, squares) in enumerate(stats):
            retained = mask.bit_count()
            mass = numerator**retained * (denominator - numerator)**(width - retained)
            raw_f += ambiguous * mass
            raw_product += ambiguous * retained * mass
            raw_squares += squares * mass
        assert ((denominator - numerator) * raw_squares ==
                denominator * raw_product - width * numerator * raw_f)
        mean = width * Fraction(numerator, denominator)
        expected = Fraction(raw_squares, denominator**width)
        assert expected**2 * (1 - Fraction(numerator, denominator)) <= (mean**2 + mean)*mean


def check_centering(width):
    for word in product((0, 1), repeat=width):
        rival = tuple(1 - bit for bit in word)
        doubled = sum((2 * bit - 1) * (bit - other) for bit, other in zip(word, rival))
        assert doubled == width


def check_shifts(width):
    for row in product((0, 1), repeat=width):
        for difference in product((-1, 0, 1), repeat=width):
            raw = sum(x * y for x, y in zip(row, difference))
            if raw % 2:
                continue
            shift = raw // 2
            layers = sum(int(shift >= j) - int(-shift >= j) for j in range(1, sum(row) + 1))
            assert shift == layers
            assert (layers + layers, layers - layers, layers - layers) == (raw, 0, 0)


def check_flips(width):
    for word, mask, pool in product(range(1 << width), repeat=3):
        translated = ((word & (pool ^ mask)).bit_count()
                      - (word & mask).bit_count() + (pool & mask).bit_count())
        flipped = word ^ mask
        assert translated == (flipped & pool).bit_count()
        # A separate block of width dummy sites pads the weight to width.
        dummy = (1 << (width - flipped.bit_count())) - 1
        padded = flipped | (dummy << width)
        assert padded.bit_count() == width
        for extra in range(1 << width):
            required = (padded & (pool | (extra << width))).bit_count()
            assert translated + (extra & dummy).bit_count() == required


def posterior_stats(masses, mask):
    """Condition a weighted prior on all signs outside the mask."""
    width = len(masses).bit_length() - 1
    indices = [i for i in range(width) if mask >> i & 1]
    fibers = {}
    for word, mass in enumerate(masses):
        if mass:
            signs = tuple(1 - 2 * (word >> i & 1) for i in indices)
            fibers.setdefault(word & ~mask, []).append((mass, signs))

    trace = frobenius = 0
    drops = [0] * width
    for fiber in fibers.values():
        total = sum(m for m, _ in fiber)
        weight = Fraction(total, sum(masses))
        sums = [sum(m * s[i] for m, s in fiber) for i in range(len(indices))]
        for i, site in enumerate(indices):
            variance = 1 - Fraction(sums[i]**2, total**2)
            trace += weight * variance
            column = 0
            for j in range(len(indices)):
                cross = sum(m * s[i] * s[j] for m, s in fiber)
                covariance = Fraction(cross * total - sums[i] * sums[j], total**2)
                column += covariance**2
            frobenius += weight * column
            if variance:
                drops[site] += weight * column / variance
            else:
                assert not column
    assert frobenius <= sum(drops)
    return trace, drops


def check_posterior(masses):
    width = len(masses).bit_length() - 1
    masks = range(1 << width)
    stats = [posterior_stats(masses, mask) for mask in masks]
    for mask, (trace, drops) in enumerate(stats):
        for site in range(width):
            assert drops[site] == trace - stats[mask & ~(1 << site)][0]
    for p in [Fraction(1, 2), Fraction(1, 3), Fraction(2, 3)]:
        lhs = covariance = bound = 0
        for mask, (trace, drops) in enumerate(stats):
            size = mask.bit_count()
            mass = p**size * (1 - p)**(width - size)
            diff = size - width * p
            lhs += mass * sum(drops)
            covariance += mass * trace * diff
            bound += mass * size * max(0, diff)
        assert (1 - p) * lhs == covariance <= bound


def certify_ratio(mean):
    """Exact lower certificate for the attainable fraction at retention 1/2."""
    size = 2 * mean
    # The common probability factor and 1/(1-alpha) cancel in the ratio.
    combinations = 1
    upper = loss = 0
    for s in range(size + 1):
        gap = abs(s - mean)
        upper += combinations * s * max(s - mean, 0)
        loss += Fraction(combinations * s * gap, 1 << gap)
        combinations = combinations * (size - s) // (s + 1)
    assert upper > 0
    return (upper - loss) / upper


if __name__ == "__main__":
    for height, width in [(1, 2), (2, 3), (3, 4)]:
        for rows in product(range(1 << width), repeat=height):
            check_matrix(rows, width)
        print(f"{height} x {width}: {2**(height * width)} binary matrices, "
              f"{2**width} restrictions each, 3 retention probabilities")
    for width in range(1, 13):
        check_centering(width)
    for width in range(1, 7):
        check_shifts(width)
    print("All centered words through length 12 and signed shifts through width 6 passed.")
    for width in range(1, 6):
        check_flips(width)
    print("All inputs, flip masks, real pools and dummy pools through width 5 passed.")
    for masses in product(range(3), repeat=8):
        if any(masses):
            check_posterior(masses)
    print("All 6560 nonzero mass vectors in {0,1,2}^8, 8 masks, 3 retention probabilities passed.")
    for mean in [16, 64, 256, 1024, 4096]:
        lower = certify_ratio(mean)
        print(f"nu = {mean:4d}, alpha = 1/2: guaranteed fraction >= "
              f"{int(10000 * lower)}/10000")
