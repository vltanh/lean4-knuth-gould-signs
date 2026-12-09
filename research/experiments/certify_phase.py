"""Compare both saddle signs with certified signs in the printed first column."""

import argparse
import csv
import ctypes as C
import math
from ctypes.util import find_library
from pathlib import Path


# Public MPFR and MPFI C structures from mpfr.h and mpfi.h (GNU/Linux ABI).
class MPFR(C.Structure):
    _fields_ = [("precision", C.c_long), ("sign", C.c_int),
                ("exponent", C.c_long), ("limbs", C.c_void_p)]


class MPFI(C.Structure):
    _fields_ = [("left", MPFR), ("right", MPFR)]


library = find_library("mpfi")
if not library:
    raise RuntimeError("Install the GNU MPFI runtime library")
mpfi = C.CDLL(library)
pointer = C.POINTER(MPFI)


def bind(name, *arguments, result=C.c_int):
    function = getattr(mpfi, "mpfi_" + name)
    function.argtypes = arguments
    function.restype = result
    return function


init = bind("init2", pointer, C.c_long, result=None)
clear = bind("clear", pointer, result=None)
enclose = bind("interv_d", pointer, C.c_double, C.c_double)
constant_pi = bind("const_pi", pointer)
bounded = bind("bounded_p", pointer)
empty = bind("is_empty", pointer)
nan = bind("nan_p", pointer)
has_zero = bind("has_zero", pointer)
is_pos = C.CFUNCTYPE(C.c_int, pointer).in_dll(mpfi, "mpfi_is_pos")


class Interval:
    def __init__(self, lower=None, upper=None, *, precision=128):
        self.value = MPFI()
        init(self.value, precision)
        if lower is not None:
            enclose(self.value, lower, lower if upper is None else upper)

    def __del__(self):
        clear(self.value)

    def sign(self):
        if nan(self.value) or not bounded(self.value) or empty(self.value) or has_zero(self.value):
            raise ArithmeticError("Interval has no certified strict sign")
        return 1 if is_pos(self.value) else -1


def operation(name, arity):
    primitive = bind(name, *([pointer] * (arity + 1)))

    def evaluate(*args):
        operands = [a if isinstance(a, Interval) else Interval(a) for a in args]
        result = Interval()
        primitive(result.value, *(a.value for a in operands))
        return result

    return evaluate


add, sub, mul, div = (operation(op, 2) for op in ("add", "sub", "mul", "div"))
log, atan, sin, cos = (operation(op, 1) for op in ("log", "atan", "sin", "cos"))
Interval.__add__ = Interval.__radd__ = add
Interval.__sub__ = sub
Interval.__rsub__ = lambda self, value: sub(value, self)
Interval.__mul__ = Interval.__rmul__ = mul
Interval.__truediv__ = div
Interval.__rtruediv__ = lambda self, value: div(value, self)
pi = Interval()
constant_pi(pi.value)


def saddle_data(angle):
    height = 2 * pi - angle
    return height * cos(angle) / sin(angle), height, angle


def residual(angle, n):
    abscissa, height, _ = saddle_data(angle)
    return abscissa + log(height / sin(angle)) - log(n)


def certified_saddle(n):
    # Binary64 proposes dyadic endpoints. The MPFI checks below certify them.
    lo, hi = 0.0, math.pi
    for _ in range(47):
        angle = (lo + hi) / 2
        height = 2 * math.pi - angle
        if height / math.tan(angle) + math.log(height / math.sin(angle)) > math.log(n):
            lo = angle
        else:
            hi = angle
    left, right = lo - 2**-41, hi + 2**-41
    if not 0 < left < right or (pi - right).sign() != 1:
        raise ArithmeticError(f"Invalid proposed bracket at row {n}")
    if residual(Interval(left), n).sign() != 1 or residual(Interval(right), n).sign() != -1:
        raise ArithmeticError(f"Saddle bracket failed at row {n}")
    # The log-index derivative is strictly negative on (0, pi), including at Re(s)=0.
    return saddle_data(Interval(left, right))


def predicted_signs(n):
    a, b, angle = certified_saddle(n)
    # Since b > 0, this expression for arg(1+s) covers both quadrants.
    arg_one_plus_s = pi / 2 - atan((1 + a) / b)
    phase = n * b / (a * a + b * b) + n * angle + arg_one_plus_s / 2
    sine = sin(phase)
    # With s=a+ib and t=1/(1+s)=c+id, -24*C(s)=2*s+3+t-7*t^2+5*t^3.
    denom = (1 + a) * (1 + a) + b * b
    c, d = (1 + a) / denom, (0 - b) / denom
    cc, dd = c * c, d * d
    real = 2 * a + 3 + c - 7 * (cc - dd) + 5 * c * (cc - 3 * dd)
    imag = 2 * b + d - 14 * c * d + 5 * d * (3 * cc - dd)
    corrected = sine * (24 * n - real) + cos(phase) * imag
    return sine.sign(), corrected.sign()


def printed_column(signs_file):
    if signs_file is not None:
        signs = signs_file.read_text().splitlines()
        if not signs or any(s not in ("+", "-") for s in signs):
            raise ValueError("Expected one certified + or - per row")
        return [1 if s == "+" else -1 for s in signs]
    with Path(__file__).with_name("row_signs_10000.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    if [int(row["n"]) for row in rows] != list(range(1, 10001)):
        raise ValueError("The certificate must contain exactly rows 1–10000 in order")
    if any(int(row["first"]) not in (-1, 1) or int(row["ambiguous"]) for row in rows):
        raise ValueError("An input row has an uncertified sign")
    return [int(row["first"]) for row in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--column", type=Path, help="output of a successful certify_column run")
    args = parser.parse_args()
    signs = printed_column(args.column)
    printed_misses = [[], []]
    scalar_misses = [[], []]
    for n, printed in enumerate(signs, start=1):
        # A_1=1 for the sequence; the initial printed row is (-delta).
        scalar = 1 if n == 1 else printed
        for j, prediction in enumerate(predicted_signs(n)):
            if prediction != printed:
                printed_misses[j].append(n)
            if prediction != scalar:
                scalar_misses[j].append(n)
    print(f"{len(signs)} saddle brackets and {2*len(signs)} strict phase signs certified.")
    for convention, misses in (("Printed", printed_misses), ("Scalar", scalar_misses)):
        print(f"{convention} leading mismatches:", misses[0])
        print(f"{convention} corrected mismatches:", misses[1])


if __name__ == "__main__":
    main()
