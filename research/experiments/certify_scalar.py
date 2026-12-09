"""Certify one Gould residual at a time with GNU MPFI and MPFR.

For n >= 2, writing q_j = j^n/j! and H_j = 1 + ... + 1/j gives

    rho_n = sum_{j>=1} q_j (n/j + gamma - H_j).

Indeed, expand the entire generating function in research/saddle-draft.md as
exp(exp(z)) times [z + gamma + sum_{k>=1} (-1)^k exp(k*z)/(k*k!)].
The constant follows from the series for E1(1) (DLMF 6.6.2). Regroup the
absolutely locally uniformly convergent sums. The coefficient of exp(j*z)/j!
is z + gamma - H_j because sum_{k=1}^j (-1)^k binom(j,k)/k = -H_j,
by integrating ((1-t)^j-1)/t on [0,1]. Taking n derivatives at zero gives
the formula above. At n=1 the j=0 term contributes one.

If 2 * 3^ceil(n/J) <= J+1, then for every j >= J we have
q_(j+1)/q_j <= exp(n/j)/(j+1) <= 1/2. Since 0 < gamma < 1 and H_j <= j,
the absolute tail is at most q_J sum_{k>=1} 2^(-k)(n+J+k+1)
= q_J (n+J+3). The code tests the outward-rounded sum against this bound.

Precision and cutoff increase together. For a nonzero residual some finite
cutoff separates the true partial sum from its tail, and sufficiently high
precision certifies that strict comparison. This is a semidecision procedure
subject to available arithmetic range and resources. An exact zero has no
strict sign certificate. The sequence initials use 0 < delta < 1 directly.
"""

import argparse
import ctypes as C
import math
from ctypes.util import find_library

from certify_phase import Interval, MPFR, bind, bounded, empty, has_zero, is_pos, nan, pointer


set_ui = bind("set_ui", pointer, C.c_ulong)
div_ui = bind("div_ui", pointer, pointer, C.c_ulong)
mul_ui = bind("mul_ui", pointer, pointer, C.c_ulong)
add = bind("add", pointer, pointer, pointer)
sub = bind("sub", pointer, pointer, pointer)
mul = bind("mul", pointer, pointer, pointer)
const_euler = bind("const_euler", pointer)

mpfr = C.CDLL(find_library("mpfr"))
power = mpfr.mpfr_ui_pow_ui
power.argtypes = [C.POINTER(MPFR), C.c_ulong, C.c_ulong, C.c_int]
power.restype = C.c_int
RNDU, RNDD = 2, 3
ULONG_MAX = C.c_ulong(-1).value


def strict_sign(value):
    if nan(value) or empty(value) or not bounded(value):
        raise ArithmeticError("MPFI exhausted its arithmetic range")
    if has_zero(value):
        return 0
    return 1 if is_pos(value) else -1


def tail_is_geometric(n, j):
    exponent = (n + j - 1) // j
    return exponent < (j + 1).bit_length() and 2 * 3**exponent <= j + 1


def enclose(n, bits, cutoff):
    """Return (strict sign, cutoff used), or None if more precision is needed."""
    if n + cutoff + 3 > ULONG_MAX:
        raise OverflowError("Index or cutoff exceeds the GNU/Linux unsigned-long ABI")
    # These Interval owners keep the MPFI limb storage alive throughout the sum.
    intervals = [Interval(precision=bits) for _ in range(11)]
    total, inverse_factorial, harmonic, gamma, term, q, weight, one, temp, tail, check = (
        x.value for x in intervals
    )
    for dest in (total, harmonic):
        set_ui(dest, 0)
    for dest in (one, inverse_factorial):
        set_ui(dest, 1)
    const_euler(gamma)
    for j in range(1, cutoff + 1):
        div_ui(inverse_factorial, inverse_factorial, j)
        div_ui(temp, one, j)
        add(harmonic, harmonic, temp)
        mul_ui(weight, temp, n)
        add(weight, weight, gamma)
        sub(weight, weight, harmonic)
        power(C.byref(q.left), j, n, RNDD)
        power(C.byref(q.right), j, n, RNDU)
        mul(q, q, inverse_factorial)
        mul(term, q, weight)
        add(total, total, term)
        if (j % 100 and j != cutoff) or not tail_is_geometric(n, j):
            continue
        mul_ui(tail, q, n + j + 3)
        sub(check, total, tail)
        if strict_sign(check) > 0:
            return 1, j
        add(check, total, tail)
        if strict_sign(check) < 0:
            return -1, j
    return None


def certify(n, bits=None, cutoff=None):
    if n < 0 or n > ULONG_MAX:
        raise ValueError("Supply a nonnegative index within the unsigned-long range")
    if n < 2:
        return (-1 if n == 0 else 1), 0, 0
    if bits is None:
        bits = 256 + math.ceil(45 * n / math.log(n)**2)
    if cutoff is None:
        cutoff = max(100, math.ceil(3 * n / math.log1p(n)))
    if bits < 2 or cutoff < 1:
        raise ValueError("The starting precision must be >= 2 and the cutoff >= 1")
    while True:
        outcome = enclose(n, bits, cutoff)
        if outcome is not None:
            sign, j = outcome
            return sign, j, bits
        bits *= 2
        cutoff *= 2


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("indices", type=int, nargs="+")
    parser.add_argument("--bits", type=int, help="starting binary precision")
    parser.add_argument("--cutoff", type=int, help="starting series cutoff")
    args = parser.parse_args()
    for n in args.indices:
        sign, j, bits = certify(n, args.bits, args.cutoff)
        detail = f"J={j}, precision={bits}" if n >= 2 else "sequence initial value"
        print(f"n={n}: sign={sign:+d} ({detail})")


if __name__ == "__main__":
    main()
