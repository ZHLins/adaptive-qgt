"""Finite checks for two-batch testing with short addresses (Python 3.10+)."""
from fractions import Fraction
from itertools import product
from math import comb, isqrt


def kernel_weights(rows, h):
    return [x.bit_count() for x in range(1 << h)
            if all((x & row).bit_count() % 2 == 0 for row in rows)]


def useful(h):
    """Full rank and a kernel word of weight at least h/4, for fair entries."""
    result = Fraction(1)
    for a in range(2, h+1):
        result *= Fraction((1 << a) - 1, 1 << a)
    light = sum(comb(h, b) for b in range((h+3)//4))
    return result * Fraction((1 << h) - light, (1 << h) - 1)


def check_matrices():
    total = 0
    for h in range(2, 5):
        count = 0
        for rows in product(range(1 << h), repeat=h-1):
            weights = kernel_weights(rows, h)
            count += len(weights) == 2 and 4*weights[1] >= h
            total += 1
        assert Fraction(count, 1 << (h*(h-1))) == useful(h)
    print(total, "binary matrices, full-rank and kernel-weight probabilities verified")


def decimal6(num, den):
    rounded = (num * 10**6 + den//2) // den
    return f"{rounded//10**6}.{rounded%10**6:06d}"


def allocation_table():
    print("Fair binary syndromes only, Bin(2w,1/2) active count, t=w")
    print("    w    one target     a targets    usable-bit ratio")
    for w in (16, 64, 256, 1024):
        a = isqrt(w)
        # Keep the common products as integer numerators over powers of two.
        # The final (2**h - 1) factor cancels in the conditional weight law.
        masses = []
        common = 2*w + (w+a-1)*(w+a)//2 - 1
        prod = 1
        for h in range(2, w+a):
            if h >= w:
                good_words = (1 << h) - sum(comb(h, b) for b in range((h+3)//4))
                bits = 2*w + h*(h+1)//2 - 1
                masses.append((comb(2*w, h)*prod*good_words) << (common - bits))
            prod *= (1 << h) - 1
        old, new = masses[0], sum(masses)
        ratio = decimal6(new*(w//a), old*w)
        print(f"{w:5d}    {decimal6(old, 1 << common)}      "
              f"{decimal6(new, 1 << common)}          {ratio}")


def diameter(words):
    return max((a ^ b).bit_count() for a in words for b in words)


def check_fibers():
    # An arbitrary support for a three-bit label conditional on side information.
    # The values of a binary feature can be constant on any subset of coordinates.
    cases = 0
    for prior in range(1, 256):
        support = [i for i in range(8) if prior >> i & 1]
        for features in range(8):
            for x in support:
                lists = []
                for mask in range(8):
                    lists.append({candidate & features for candidate in support
                                  if (candidate ^ x) & ~mask == 0})
                diam = [diameter(fiber) for fiber in lists]
                for mask, fiber in enumerate(lists):
                    for i in range(3):
                        smaller = mask & ~(1 << i)
                        assert lists[smaller] <= fiber
                        assert diam[smaller] <= diam[mask]
                    cases += 1
                    # Under one more fair thinning, a competitor can survive
                    # only if every coordinate differing from the truth is retained.
                    for y in fiber:
                        survivors = sum(y in lists[mask & keep] for keep in range(8))
                        distance = (y ^ (x & features)).bit_count()
                        assert survivors * (1 << distance) <= 8
                for cap in range(1, 4):
                    stats = [min(cap, d) for d in diam]
                    # Check the derivative by exact differentiation at a=1/3.
                    numerator = centered = 0
                    for mask, val in enumerate(stats):
                        size = mask.bit_count()
                        mass = 2**(3-size)
                        derivative = 0
                        if size:
                            derivative += size*mass
                        if size < 3:
                            derivative -= (3-size)*(mass//2)
                        numerator += val*derivative
                        centered += val*mass*(size-1)
                    assert 2*numerator == 3*centered and numerator >= 0
    print(cases, "prior, feature, truth and initial mask cases passed")


def check_pool_bound():
    # Count shifts in a replacement that can depend on two features at each site.
    cases = 0
    for truth in product(range(4), repeat=3):
        for rival in product(range(4), repeat=3):
            shift = [a ^ b for a, b in zip(truth, rival)]
            d = [sum(bool(v & bit) for v in shift) for bit in (1, 2)]
            for rule in range(16):
                change = abs(sum(((rule >> a) & 1)-((rule >> b) & 1)
                                 for a, b in zip(truth, rival)))
                assert change <= min(3, sum(d))
                assert change**2 <= 2*sum(a*a for a in d)
                cases += 1
    print(cases, "two-feature pool comparisons passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_matrices()
    check_fibers()
    check_pool_bound()
    allocation_table()
