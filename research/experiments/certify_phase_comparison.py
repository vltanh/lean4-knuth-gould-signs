"""Decide first-correction agreement or abstain using a growing-order phase.

For n >= 2^1500 the chosen order p has the effective bound
|actual normalized residual - Y_p| < n^(-p)/4 (see effective-phase.md).
All signs use outward-rounded GNU MPFI/MPFR intervals.
"""

import argparse
from math import factorial, isqrt
import sys

from certify_far_phase import (Ball, between, complex_poly, constant_pi, enclose_saddle,
                               log_index_residual, saddle_from_parameter, sign_or_unknown)


class RefineSaddle(ArithmeticError):
    """The bisection result needs a larger working precision."""


def bisect_saddle(n):
    bits = n.bits
    pi = Ball(bits)
    constant_pi(pi.value)
    two_pi, log_n = 2*pi, n.unary("log")
    lo, hi = Ball(bits, 1), Ball(bits, bits)
    # On this domain f(1)<0 and f(bits)>0 since log(n)<bits. Verify both.
    if (sign_or_unknown(log_index_residual(lo, two_pi, log_n)[0]) != -1 or
            sign_or_unknown(log_index_residual(hi, two_pi, log_n)[0]) != 1):
        raise RefineSaddle("Could not certify the initial bisection bracket")
    for _ in range(bits//2 + bits.bit_length() + 8):
        mid = ((lo + hi)/2).upper_point()
        residual, _ = log_index_residual(mid, two_pi, log_n)
        sign = sign_or_unknown(residual)
        if sign < 0:
            lo = mid
        elif sign > 0:
            hi = mid
        else:
            # f'>1 also resolves a midpoint indistinguishable from the root.
            radius = residual.unary("abs")
            lo, hi = mid - radius, mid + radius
            break
    return saddle_from_parameter(between(lo, hi), two_pi)


def tight_saddle(n):
    tolerance = 1/Ball(n.bits, 1 << (n.bits//2))
    if sign_or_unknown(tolerance) != 1:
        raise ArithmeticError("MPFR exponent range does not resolve the saddle tolerance")

    def tight(saddle):
        return all(sign_or_unknown(tolerance - (v-v).upper_point()) == 1 for v in saddle)

    try:
        saddle = enclose_saddle(n)
        if tight(saddle):
            return saddle
    except ArithmeticError:
        pass
    saddle = bisect_saddle(n)
    if not tight(saddle):
        raise RefineSaddle("Bisection enclosure is too wide at this precision")
    return saddle


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def scale(z, scalar):
    return z[0]*scalar, z[1]*scalar


def div_ui(z, scalar):
    return z[0]/scalar, z[1]/scalar


def angular_coefficients(a, b, weight):
    """Coefficients i^(j+2) T_(j+2)(s)/(s (j+2)!) for j=1,...,weight."""
    coefficients = [None]
    stirling = [1]
    for m in range(1, weight+3):
        stirling = [0] + [stirling[k-1] + k*stirling[k] for k in range(1, m)] + [1]
        if m < 3:
            continue
        x, y = complex_poly(a, b, list(reversed(stirling[1:])))
        for _ in range(m % 4):
            x, y = 0-y, x
        coefficients.append(div_ui((x, y), factorial(m)))
    return coefficients


def scores(index, bits, order):
    """Enclose Y1, Y_order and the rational threshold n^-order."""
    n = Ball(bits, index)
    a, b, theta = tight_saddle(n)
    phase = n*(theta + b/(a*a+b*b)) + (b/(1+a)).unary("atan")/2
    sine, cosine = phase.unary("sin"), phase.unary("cos")
    zero = Ball(bits, 0)
    one = Ball(bits, 1)
    base = (one, zero)
    den = (1+a)*(1+a) + b*b
    inv_d = ((1+a)/den, (0-b)/den)
    moments = [base]
    for k in range(1, 3*order + 1):
        moments.append(scale(mul(moments[-1], inv_d), 2*k-1))
    coeff = angular_coefficients(a, b, 2*order)

    # The weight-m term with ell factors has degree m+2*ell in the
    # Gaussian variable. Odd weights integrate to zero.
    rows = [[base]]
    multiplier = base
    inverse_n_power = one
    first = None
    for m in range(1, 2*order + 1):
        row = [(zero, zero)]*(m+1)
        for j in range(1, m+1):
            factor = div_ui(scale(coeff[j], j), m)
            for ell, previous in enumerate(rows[m-j]):
                row[ell+1] = add(row[ell+1], mul(factor, previous))
        rows.append(row)
        if m % 2 == 0:
            inverse_n_power = inverse_n_power/n
            correction = (zero, zero)
            for ell, value in enumerate(row):
                correction = add(correction, mul(value, moments[m//2 + ell]))
            multiplier = add(multiplier, scale(correction, inverse_n_power))
            if m == 2:
                first = sine*multiplier[0] - cosine*multiplier[1]
    return first, sine*multiplier[0] - cosine*multiplier[1], inverse_n_power


def certify(index, guard_bits=96):
    if index < 1 or guard_bits < 32:
        raise ValueError("Use a positive index and at least 32 guard bits")
    if index < 1 << 1500:
        return "?", 0, 0, 0, 0
    size = index.bit_length()
    order = max(2, isqrt((size-1)//2000) - 1)
    bits = size + guard_bits
    while True:
        try:
            first, high, q = scores(index, bits, order)
        except RefineSaddle:
            bits *= 2
            continue
        if sign_or_unknown(q/4) != 1:
            raise ArithmeticError("MPFR exponent range does not resolve n^(-p)/4")
        f = sign_or_unknown(first)
        h = sign_or_unknown(high)
        actual = h if h and sign_or_unknown(high.unary("abs") - q/4) == 1 else 0
        if f and actual:
            return ("agrees" if f == actual else "disagrees"), f, actual, order, bits
        # A small unresolved score may be zero. Stop as soon as the
        # whole uncertain interval lies strictly inside the wider band.
        if ((not f and sign_or_unknown(q - first.unary("abs")) == 1) or
                (not actual and sign_or_unknown(q - high.unary("abs")) == 1)):
            return "?", f, actual, order, bits
        bits *= 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inp = parser.add_mutually_exclusive_group(required=True)
    inp.add_argument("index", nargs="?", help="positive decimal or hexadecimal integer")
    inp.add_argument("--pow2", type=int, metavar="K", help="base index 2^K")
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--guard-bits", type=int, default=96)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parser.parse_args()
    try:
        if args.pow2 is None:
            base = int(args.index, 16 if args.index.lower().startswith("0x") else 10)
        else:
            if args.pow2 < 0:
                parser.error("K must be nonnegative")
            base = 1 << args.pow2
        result, first, actual, order, bits = certify(base + args.offset, args.guard_bits)
    except ValueError as exc:
        parser.error(str(exc))
    except ArithmeticError as exc:
        parser.exit(2, f"Abstained: {exc}\n")
    labels = {-1: "-", 0: "?", 1: "+"}
    if order == 0:
        print("?  n is below the effective contour cutoff")
    else:
        print(f"p={order}  Y1={labels[first]}  residual={labels[actual]}  "
              f"first comparison={result}  precision={bits} bits")


if __name__ == "__main__":
    main()
