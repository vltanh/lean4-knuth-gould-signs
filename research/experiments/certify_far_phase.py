"""Certify the first corrected phase and the Gould residual at n >= 2^1500.

Uses the effective second-order contour bound in the research manuscript:
the normalized residual differs from Y_2 by at most n^(-5/2). All numerical
operations that affect a sign are outward rounded by GNU MPFI/MPFR.
"""

import argparse
import ctypes as C
from ctypes.util import find_library

from certify_phase import Interval, MPFR, bind, bounded, constant_pi, empty, nan, pointer


mpfr_pointer = C.POINTER(MPFR)
set_str = bind("set_str", pointer, C.c_char_p, C.c_int)
set_fr = bind("set_fr", pointer, mpfr_pointer)
interv_fr = bind("interv_fr", pointer, mpfr_pointer, mpfr_pointer)
binary_ops = {k: bind(k, pointer, pointer, pointer) for k in ("add", "sub", "mul", "div")}
unary_ops = {k: bind(k, pointer, pointer) for k in ("abs", "log", "atan", "sin", "cos", "sqrt")}
mpfr = C.CDLL(find_library("mpfr"))
get_exp = mpfr.mpfr_get_exp
get_exp.argtypes = [mpfr_pointer]
get_exp.restype = C.c_long
# MPFR_PREC_MAX, from the public MPFR interface on this ABI.
MAX_PRECISION = (1 << (C.sizeof(C.c_long)*8 - 1)) - 1 - 256


class Ball(Interval):
    """An MPFI interval. All operands and outputs use the chosen precision."""

    def __init__(self, bits, integer=None):
        if not 2 <= bits <= MAX_PRECISION:
            raise ArithmeticError("Precision exceeds the MPFR range")
        super().__init__(precision=bits)
        self.bits = bits
        if integer is not None:
            # Hexadecimal works even beyond Python's decimal conversion limit.
            if set_str(self.value, format(integer, "x").encode(), 16):
                raise ArithmeticError("MPFI could not set the integer exactly")
            self.checked()

    def __del__(self):
        if hasattr(self, "value"):
            super().__del__()

    def checked(self):
        if nan(self.value) or empty(self.value) or not bounded(self.value):
            raise ArithmeticError("MPFI exhausted its arithmetic range")
        return self

    def binary(self, other, op):
        if isinstance(other, int):
            other = Ball(self.bits, other)
        result = Ball(self.bits)
        binary_ops[op](result.value, self.value, other.value)
        return result.checked()

    def unary(self, op):
        result = Ball(self.bits)
        unary_ops[op](result.value, self.value)
        return result.checked()

    def __add__(self, other):
        return self.binary(other, "add")

    __radd__ = __add__

    def __sub__(self, other):
        return self.binary(other, "sub")

    def __rsub__(self, other):
        return Ball(self.bits, other) - self

    def __mul__(self, other):
        return self.binary(other, "mul")

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self.binary(other, "div")

    def __rtruediv__(self, other):
        return Ball(self.bits, other) / self

    def upper_point(self):
        result = Ball(self.bits)
        set_fr(result.value, C.byref(self.value.right))
        return result.checked()


def between(lower, upper):
    """Outward interval from the lower left endpoint to the upper right."""
    bracket = Ball(lower.bits)
    interv_fr(bracket.value, C.byref(lower.value.left), C.byref(upper.value.right))
    return bracket.checked()


def saddle_from_parameter(bracket, two_pi):
    if bracket.sign() != 1:
        raise ArithmeticError("The certified saddle bracket must be positive")
    theta = (1 / bracket).unary("atan")
    b = two_pi - theta
    return bracket*b, b, theta


def log_index_residual(u, two_pi, log_n):
    theta = (1 / u).unary("atan")
    b = two_pi - theta
    norm = 1 + u*u
    residual = u*b + (b*norm.unary("sqrt")).unary("log") - log_n
    derivative = b + (2*u + 1/b)/norm
    return residual, derivative


def enclose_saddle(n):
    bits = n.bits
    pi = Ball(bits)
    constant_pi(pi.value)
    two_pi = 2*pi
    log_n = n.unary("log")
    u = (log_n / two_pi).upper_point()
    for _ in range(bits.bit_length() + 3):
        residual, derivative = log_index_residual(u, two_pi, log_n)
        u = (u - residual / derivative).upper_point()
        if u.sign() != 1:
            raise ArithmeticError("The proposed saddle parameter must be positive")

    # f(0+) = log(3*pi/2) - log(n) < 0 and f(+infinity) = +infinity.
    # In the shifted equation above f'(u)=b+(2u+1/b)/(1+u²)>1 on u>0.
    # The mean value theorem therefore gives |u-u_true| <= |f(u)|.
    residual, _ = log_index_residual(u, two_pi, log_n)
    radius = residual.unary("abs")
    return saddle_from_parameter(between(u - radius, u + radius), two_pi)


def complex_poly(re, im, coefficients):
    """Horner evaluation at re + i*im, highest coefficient first."""
    x, y = Ball(re.bits, coefficients[0]), Ball(re.bits, 0)
    for c in coefficients[1:]:
        x, y = x*re - y*im + c, x*im + y*re
    return x, y


def sign_or_unknown(interval):
    try:
        return interval.sign()
    except ArithmeticError:
        return 0


def model_values(index, bits):
    if index < 1 << 1500:
        raise ValueError("The contour bound requires n >= 2^1500")
    if bits < index.bit_length():
        raise ValueError("Working precision must represent the index exactly")
    n = Ball(bits, index)
    a, b, theta = enclose_saddle(n)
    phi = n*(theta + b/(a*a+b*b)) + (b/(1+a)).unary("atan")/2
    sine, cosine = phi.unary("sin"), phi.unary("cos")
    inv_n = 1/n
    den = (1+a)*(1+a) + b*b
    c, d = (1+a)/den, (0-b)/den  # t = 1/(1+s)
    # Partial fractions in GouldCorrectedCrossings.lean, evaluated separately
    # in real and imaginary parts, retain a scale near one for both scores.
    cx, cy = complex_poly(c, d, [-5, 7, -1, 0])
    c1x, c1y = (cx - 2*a - 3)/24, (cy - 2*b)/24
    re1, im1 = 1 + c1x*inv_n, c1y*inv_n
    first = sine*re1 - cosine*im1
    dx, dy = complex_poly(c, d, [385, -910, 539, 92, -113, -2, 0])
    c2x = (4*(a*a-b*b) - 36*a + 13 + dx)/1152
    c2y = (8*a*b - 36*b + dy)/1152
    second = first + (sine*c2x - cosine*c2y)*inv_n*inv_n
    error = inv_n*inv_n / n.unary("sqrt")
    companion = cosine*re1 + sine*im1  # |S_1| cos(Phi_1)
    return first, second, error, companion


def classify(index, bits):
    first, second, error, _ = model_values(index, bits)
    margin = second.unary("abs") - error
    actual_sign = sign_or_unknown(second) if sign_or_unknown(margin) == 1 else 0
    exponent = get_exp(C.byref(margin.value.left)) - 1 if actual_sign else None
    return sign_or_unknown(first), sign_or_unknown(second), actual_sign, exponent


def certify(index, guard_bits):
    if guard_bits < 32:
        raise ValueError("Use at least 32 guard bits")
    size = index.bit_length()
    for scale in (1, 2, 4):
        bits = scale*size + guard_bits
        first, second, actual, exponent = classify(index, bits)
        if first and actual:
            break
    return first, second, actual, exponent, bits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inp = parser.add_mutually_exclusive_group(required=True)
    inp.add_argument("index", nargs="?", help="exact decimal integer or 0x-prefixed hexadecimal")
    inp.add_argument("--pow2", type=int, metavar="K", help="start with the exact index 2^K")
    parser.add_argument("--offset", type=int, default=0, help="add this exact integer to the index")
    parser.add_argument("--guard-bits", type=int, default=96)
    parser.add_argument("--score-bound", action="store_true",
                        help="also certify its dyadic upper bound and side of the nearest phase crossing")
    args = parser.parse_args()
    if args.pow2 is not None and args.pow2 < 0:
        parser.error("K must be nonnegative")
    if args.index is not None:
        if args.index.lower().startswith("0x"):
            index = int(args.index, 16)
        else:
            if not args.index.isascii() or not args.index.isdecimal():
                parser.error("supply an unsigned decimal or 0x-prefixed hexadecimal index")
            # Read blockwise to accept arbitrarily many decimal digits.
            index = 0
            for j in range(0, len(args.index), 9):
                block = args.index[j:j+9]
                index = index*10**len(block) + int(block)
    else:
        index = 1 << args.pow2
    try:
        first, second, actual, exp, bits = certify(index + args.offset, args.guard_bits)
    except ArithmeticError as exc:
        parser.exit(2, f"Abstained: {exc}\n")
    except ValueError as exc:
        parser.error(str(exc))
    labels = {-1: "-", 0: "?", 1: "+"}
    status = "agrees" if first == actual else "disagrees"
    if args.pow2 is not None:
        offset = f"{args.offset:+d}" if args.offset else ""
        description = f"2^{args.pow2}{offset}"
    elif len(args.index) <= 80 and not args.offset:
        description = args.index
    else:
        description = f"({(index + args.offset).bit_length()}-bit integer)"
    print(f"n={description}  Y1={labels[first]}  Y2={labels[second]}  residual={labels[actual]}  precision={bits} bits")
    if args.score_bound:
        first_score, _, _, companion = model_values(index + args.offset, bits)
        cosine_sign = sign_or_unknown(companion)
        if first and cosine_sign:
            side = "above" if first == cosine_sign else "below"
            print(f"cos(Phi1)={labels[cosine_sign]}; Phi1 is {side} its nearest multiple of pi.")
        else:
            print("Side of the nearest phase crossing undecided.")
        magnitude = first_score.unary("abs").upper_point()
        if sign_or_unknown(magnitude) == 1:
            upper_exp = get_exp(C.byref(magnitude.value.right))
            print(f"|Y1| < 2^({upper_exp})")
        else:
            print("|Y1| = 0")
    if actual:
        print(f"|Y2| - n^(-5/2) >= 2^({exp})")
    print(f"First correction {status}." if first and actual else "First-correction comparison undecided.")


if __name__ == "__main__":
    main()
