"""Verify the finite arithmetic in the uniform 2-adic ratio bound."""

from collections import Counter
from math import comb, factorial


MODULUS = 64
FALLING_FACTORIALS = (
    (1,),
    (0, 1),
    (0, -1, 1),
    (0, 2, -3, 1),
    (0, -6, 11, -6, 1),
)


def coefficient_valuation(residue):
    """Return the valuation truncated at six for a residue modulo 64."""
    return (residue & -residue).bit_length() - 1 if residue else 6


def sequences():
    gould = [0]
    bell = [1]
    for n in range(71):
        weights = [comb(n, i) for i in range(n + 1)]
        gould.append(int(n == 0) + sum(w * a for w, a in zip(weights, gould)))
        bell.append(sum(w * b for w, b in zip(weights, bell)))
    return gould, bell


def truncated_interpolant(values, residue_class):
    """First five Newton terms in the monomial basis, modulo 64."""
    samples = [values[residue_class + 12 + 12 * k] for k in range(5)]
    coefficients = [0] * 5
    for h, falling in enumerate(FALLING_FACTORIALS):
        denominator = factorial(h)
        power_of_two = denominator & -denominator
        assert samples[0] % power_of_two == 0
        multiplier = (
            (samples[0] // power_of_two)
            * pow(denominator // power_of_two, -1, MODULUS)
        )
        for degree, coefficient in enumerate(falling):
            coefficients[degree] += multiplier * coefficient
        samples = [right - left for left, right in zip(samples, samples[1:])]
    return [value % MODULUS for value in coefficients]


def main():
    gould, bell = sequences()
    determinants = [
        (gould[n] * bell[n + 12] - gould[n + 12] * bell[n]) % MODULUS
        for n in range(12, 24)
    ]
    assert determinants == [28, 60, 24, 36, 20, 40, 4, 60, 32, 28, 52, 48]
    pairs = [
        (truncated_interpolant(gould, ell), truncated_interpolant(bell, ell))
        for ell in range(12)
    ]
    # If the rational numerator is even, the primitive denominator is odd.
    # The odd constant term and even nonconstant terms then give degree zero.
    assert all(u[0] % 2 == 1 and all(v % 2 == 0 for v in u[1:]) for u, _ in pairs)
    assert all(all(v % 2 == 0 for v in b[1:]) for _, b in pairs)

    degree_counts = Counter()
    block_counts = Counter()
    max_degree = 0
    for slope in range(MODULUS):
        total_degree = 0
        block_bound = 0
        for u, b in pairs:
            valuations = [
                coefficient_valuation((slope * x - y) % MODULUS)
                for x, y in zip(u, b)
            ]
            level = min(valuations)
            assert level <= 5
            degree = max(i for i, v in enumerate(valuations) if v == level)
            total_degree += degree
            block_bound += 1 if degree == 1 and level <= 3 else 2 * degree
            max_degree = max(max_degree, degree)
        degree_counts[total_degree] += 1
        block_counts[block_bound] += 1
    assert max_degree == 2
    assert degree_counts == {0: 12, 1: 16, 2: 16, 3: 4, 6: 16}
    assert block_counts == {0: 12, 1: 12, 2: 20, 5: 4, 6: 16}
    print("Determinants modulo 64:", determinants)
    print("Total-degree frequencies:", dict(sorted(degree_counts.items())))
    print("Maximum individual degree:", max_degree)
    print("Block-bound frequencies:", dict(sorted(block_counts.items())))


if __name__ == "__main__":
    main()
