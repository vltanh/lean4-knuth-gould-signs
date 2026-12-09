"""Check a contiguous block of first-correction signs under a uniform error bound.

Given |R(n)-Y1(n)| <= c/n^k on the requested range, a fixed-point enclosure
of Phi/pi filters most rows. The supplied bound must dominate the manuscript's
uniform bound on the entire requested range (2^-15 from 20000 or 2^-29 from
1000000). A strict MPFI score check and the independent local-contour
quadrature resolve the other rows. Each normalized contour sign
stands on its own. The digest uses one ASCII '+' or '-' per row, with no newline.
"""

import argparse
import ctypes as C
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from multiprocessing import Pool

from certify_far_phase import Ball, enclose_saddle, complex_poly, mpfr, mpfr_pointer, sign_or_unknown
from certify_local_phase import certify as contour_sign
from certify_phase import constant_pi


SCALE = 1 << 50
get_double = mpfr.mpfr_get_d
get_double.argtypes = [mpfr_pointer, C.c_int]
get_double.restype = C.c_double


def outward(interval, upper):
    endpoint = interval.value.right if upper else interval.value.left
    value = get_double(C.byref(endpoint), 2 if upper else 3)  # MPFR_RNDU/RNDD
    num, den = value.as_integer_ratio()
    return -((-num*SCALE)//den) if upper else num*SCALE//den


def anchor(index):
    bits = index.bit_length() + 80
    n = Ball(bits, index)
    pi = Ball(bits)
    constant_pi(pi.value)
    a, b, theta = enclose_saddle(n)
    phase = n*(theta+b/(a*a+b*b)) + (b/(1+a)).unary("atan")/2
    turns = phase/pi
    slope = theta/pi
    return outward(turns, False), outward(turns, True), outward(slope, False), outward(slope, True)


def first_score(n):
    a, b, theta = enclose_saddle(n)
    phase = n*(theta+b/(a*a+b*b)) + (b/(1+a)).unary("atan")/2
    den = (1+a)*(1+a)+b*b
    cx, cy = complex_poly((1+a)/den, (0-b)/den, [-5,7,-1,0])
    return phase.unary("sin")*(1+(cx-2*a-3)/(24*n)) - phase.unary("cos")*(cy-2*b)/(24*n)


def resolve(task):
    index, coefficient, order = task
    bits = index.bit_length()+96
    n = Ball(bits, index)
    error = Ball(bits, coefficient.numerator)/(coefficient.denominator * index**order)
    score = first_score(n)
    first = sign_or_unknown(score)
    if first and sign_or_unknown(score.unary("abs") - error) == 1:
        return index, first, first, "phase"
    _, prediction, actual, _, _ = contour_sign(index, bits, 6+isqrt(2*index.bit_length()), 2048)
    if not prediction or not actual:
        raise ArithmeticError(f"Unresolved contour or predictor at row {index}")
    if first and first != prediction:
        raise ArithmeticError(f"Inconsistent phase enclosures at row {index}")
    return index, prediction, actual, "contour"


def range_check(start, stop, coefficient, order, block_size, workers):
    if not (20000 <= start <= stop) or coefficient <= 0 or order < 0 or block_size < 1 or workers < 1:
        raise ValueError("Expected 20000 <= start <= stop, nonnegative order and positive other parameters")
    proved_den = 1 << (29 if start >= 1000000 else 15)
    if proved_den*coefficient < stop**order:
        raise ValueError(f"The requested bound is below the proved 1/{proved_den} margin at the upper endpoint")
    signs = bytearray(stop-start+1)
    pending = []
    left = anchor(start)
    for lo in range(start, stop+1, block_size):
        end = min(stop+1, lo+block_size)
        right = anchor(end)
        # theta decreases; |Phi'/pi - theta/pi| <= 1/(6 lo) on this block.
        slope_guard = (SCALE + 6*lo-1)//(6*lo)
        lower_slope, upper_slope = right[2]-slope_guard, left[3]+slope_guard
        # |Y1-sin(Phi)| <= (bit_length(n)+15)/(12n), using the first
        # coefficient's partial fractions and |1+s|>1. A turn distance
        # t <= 1/2 gives |sin(pi*t)| >= 2*t.
        ed = 2*coefficient.denominator*lo**order
        margin = (SCALE*coefficient.numerator+ed-1)//ed
        margin += (SCALE*(end.bit_length()+15) + 24*lo-1)//(24*lo)
        low, high = left[:2]
        for n in range(lo, end):
            cell = low//SCALE
            if low > cell*SCALE+margin and high < (cell+1)*SCALE-margin:
                signs[n-start] = ord("-") if cell % 2 else ord("+")
            else:
                pending.append((n, coefficient, order))
            low += lower_slope
            high += upper_slope
        left = right

    fast = len(signs)-len(pending)
    print(f"rows {start}..{stop}: {fast} certified by phase blocks, {len(pending)} to refine", flush=True)

    phase_count = contour_count = 0
    mismatches = []
    with Pool(workers) as pool:
        for n, first, actual, method in pool.imap_unordered(resolve, pending, chunksize=8):
            if signs[n-start] or actual not in (-1, 1):
                raise ArithmeticError(f"Duplicate or invalid sign at row {n}")
            signs[n-start] = ord("+") if actual > 0 else ord("-")
            if method == "phase":
                phase_count += 1
            else:
                contour_count += 1
            if first != actual:
                mismatches.append(n)
    if 0 in signs or fast + phase_count + contour_count != len(signs):
        raise ArithmeticError("Incomplete range")
    print(f"contour bound: |R-Y1| <= ({coefficient})/n^{order}")
    print(f"complete coverage: {len(signs)}; block={fast}, phase={phase_count}, contour={contour_count}")
    print("first-correction mismatches:", sorted(mismatches))
    print("actual signs SHA-256 (one ASCII sign per row):", sha256(signs).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("--coefficient", type=Fraction, default=Fraction(1, 32768))
    parser.add_argument("--power", type=int, default=0)
    parser.add_argument("--block-size", type=int, default=64)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    range_check(args.start, args.stop, args.coefficient, args.power, args.block_size, args.workers)


if __name__ == "__main__":
    main()
