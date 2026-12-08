"""Certify signs of both saddle formulas on rows 100–10000 with GNU MPFI."""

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
    def __init__(self, lower=None, upper=None):
        self.value = MPFI()
        init(self.value, 128)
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


def saddle_data(u):
    angle = atan(1 / u)
    height = 2 * pi - angle
    return u * height, height, angle


def residual(u, n):
    a, b, _ = saddle_data(u)
    return a + log(a * a + b * b) / 2 - log(n)


def certified_saddle(n):
    # Binary64 only proposes dyadic endpoints. The two MPFI checks prove them.
    lo, hi = 0.25, 2.0
    for _ in range(45):
        u = (lo + hi) / 2
        b = 2 * math.pi - math.atan(1 / u)
        if u * b + math.log(b * math.hypot(1, u)) < math.log(n):
            lo = u
        else:
            hi = u
    left, right = lo - 2**-40, hi + 2**-40
    if not 0 < left < right:
        raise ArithmeticError(f"Invalid proposed bracket at row {n}")
    if residual(Interval(left), n).sign() != -1 or residual(Interval(right), n).sign() != 1:
        raise ArithmeticError(f"Saddle bracket failed at row {n}")
    # b, u*b and b*sqrt(1+u*u) strictly increase for u>0.
    return saddle_data(Interval(left, right))


def predicted_signs(n):
    a, b, angle = certified_saddle(n)
    phase = n * b / (a * a + b * b) + n * angle + atan(b / (1 + a)) / 2
    sine = sin(phase)
    # With s=a+ib and t=1/(1+s)=c+id, -24*C(s)=2*s+3+t-7*t^2+5*t^3.
    denom = (1 + a) * (1 + a) + b * b
    c, d = (1 + a) / denom, (0 - b) / denom
    cc, dd = c * c, d * d
    real = 2 * a + 3 + c - 7 * (cc - dd) + 5 * c * (cc - 3 * dd)
    imag = 2 * b + d - 14 * c * d + 5 * d * (3 * cc - dd)
    corrected = sine * (24 * n - real) + cos(phase) * imag
    return sine.sign(), corrected.sign()


def main():
    misses = [[], []]
    path = Path(__file__).with_name("row_signs_10000.csv")
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    if [int(row["n"]) for row in rows] != list(range(1, 10001)):
        raise ValueError("The certificate must contain exactly rows 1–10000 in order")
    for row in rows[99:]:
        n, sign = int(row["n"]), int(row["first"])
        if sign not in (-1, 1) or int(row["ambiguous"]) != 0:
            raise ValueError(f"Invalid certified row {n}")
        for errors, prediction in zip(misses, predicted_signs(n)):
            if prediction != sign:
                errors.append(n)
    print("9901 saddle brackets and 19802 strict phase signs certified.")
    print("Leading phase mismatches:", misses[0])
    print("Corrected phase mismatches:", misses[1])


if __name__ == "__main__":
    main()
