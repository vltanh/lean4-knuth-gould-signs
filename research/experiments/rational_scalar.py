"""Evaluate the fixed rational Gould sign rules in research/series-signs.md.

The Bernoulli recurrence uses quadratic work in the number of required
coefficients. For large individual indices use certify_scalar.py instead.
"""

import argparse
from fractions import Fraction
from math import comb, factorial


def approximate_gamma(bits):
    """Return the manuscript's rational g within 2**(-bits) of Euler's constant."""
    h = (bits - 1).bit_length()
    m = 1 << h
    log_two = sum(Fraction(2, (2*i + 1) * 3**(2*i + 1)) for i in range(bits))
    harmonic = sum(Fraction(1, j) for j in range(1, m + 1))
    value = harmonic - h * log_two - Fraction(1, 2*m)
    even_bernoulli = [Fraction(1)]
    for r in range(1, bits):
        # Sum binom(2r+1,k)*B_k for even k < 2r. The B_1 term is -(2r+1)/2.
        degree = 2*r + 1
        previous = sum(comb(degree, 2*k) * b for k, b in enumerate(even_bernoulli))
        bernoulli = Fraction(1, 2) - previous / degree
        even_bernoulli.append(bernoulli)
        value += bernoulli / ((2*r) * m**(2*r))
    return value


def fixed_certificate(n, quadratic=False, exponential=False):
    """Return '+' or '-' on a strict certificate, and '?' on an abstention."""
    if n < 0:
        raise ValueError("The index must be nonnegative")
    if n < 2:
        return "-" if n == 0 else "+"
    if quadratic and exponential:
        raise ValueError("Choose a single cutoff")
    result = at_cutoff(n, 4*n)
    if result == "?" and (quadratic or exponential):
        result = at_cutoff(n, 4*n**2)
    if result == "?" and exponential and n > 2:
        result = at_cutoff(n, 4**n)
    return result


def at_cutoff(n, cutoff):
    """Evaluate one prescribed enclosure for n >= 2 and cutoff >= 4*n."""
    bits = (48 * factorial(cutoff) - 1).bit_length()
    gamma = approximate_gamma(bits)
    harmonic = total = mass = Fraction(0)
    denominator = 1
    for j in range(1, cutoff + 1):
        harmonic += Fraction(1, j)
        denominator *= j
        weight = Fraction(j**n, denominator)
        total += weight * (Fraction(n, j) + gamma - harmonic)
        mass += weight
    error = (n + cutoff + 3) * weight + mass / (1 << bits)
    if total > error:
        return "+"
    if total < -error:
        return "-"
    return "?"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, nargs="+")
    cutoff = parser.add_mutually_exclusive_group()
    cutoff.add_argument("--quadratic", action="store_true", help="raise J to 4n^2 on an abstention")
    cutoff.add_argument("--exponential", action="store_true",
                        help="raise J through 4n^2 to 4^n on abstentions")
    args = parser.parse_args()
    if any(n < 0 for n in args.index):
        parser.error("all indices must be nonnegative")
    for n in args.index:
        print(n, fixed_certificate(n, args.quadratic, args.exponential))


if __name__ == "__main__":
    main()
