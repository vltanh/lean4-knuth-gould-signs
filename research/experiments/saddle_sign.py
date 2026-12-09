"""Numerically evaluate the scalar Lambert W sign rule in sparse-crossings.md."""
import argparse
from math import comb, factorial

import mpmath as mp


def saddle_multiplier(s, n, order):
    """Finite Gaussian moment sum S_order(n) at s=W_1(n)."""
    weight = 2 * order
    # T_m(s) are the Touchard polynomials. The degree-m angular derivative
    # of the exponent at the saddle is n i^m T_m(s)/s, for m >= 2.
    touchard = [mp.mpc(1)]
    for m in range(weight + 2):
        touchard.append(s * sum(comb(m, k) * touchard[k] for k in range(m + 1)))
    c = [0] + [
        mp.j ** (j + 2) * touchard[j + 2] / (s * factorial(j + 2))
        for j in range(1, weight + 1)
    ]

    moments = [mp.mpc(1)]
    for k in range(1, 3 * order + 1):
        moments.append((2 * k - 1) * moments[-1] / (1 + s))

    # If A_m is the weight-m exponential coefficient, its l-factor
    # term has degree m+2*l in the normalized displacement sqrt(n)*u.
    a = [[mp.mpc(1)]]
    multiplier = mp.mpc(1)
    for m in range(1, weight + 1):
        row = [mp.mpc(0) for _ in range(m + 1)]
        for j in range(1, m + 1):
            factor = j * c[j] / m
            for ell, previous in enumerate(a[m - j]):
                row[ell + 1] += factor * previous
        a.append(row)
        if m % 2 == 0:
            k = m // 2
            multiplier += sum(v * moments[k + ell] for ell, v in enumerate(row)) / n**k
    return multiplier


def score_and_margin(n, order):
    s = mp.lambertw(n, 1)
    phase = n * (mp.arg(s) - mp.im(1 / s)) + mp.arg(1 + s) / 2
    score = -mp.im(mp.exp(-mp.j * phase) * saddle_multiplier(s, n, order))
    return score, abs(score) - mp.power(n, -mp.mpf(order) / 2)


def evaluate(n, order, digits):
    size = len(str(n))
    if order is None:
        with mp.workdps(digits + size + 10):
            order = int(mp.floor(mp.log(mp.log(n)))) if n >= 3 else 0

    precision = digits + size * (2 + (order + 1) // 2) + 10
    with mp.workdps(precision):
        old = score_and_margin(n, order)
    for _ in range(3):
        precision += max(30, digits)
        with mp.workdps(precision):
            values = score_and_margin(n, order)
            # A numerical stability check, not an enclosure. Never infer an
            # exact zero or a boundary decision from rounded zero.
            stable = [v != 0 and 16 * abs(v - w) < abs(v) for v, w in zip(values, old)]
            if all(stable):
                break
            old = values
    score, margin = values
    sign = ('+' if score > 0 else '-') if stable[0] else '?'
    flag = ('yes' if margin < 0 else 'no') if stable[1] else '?'
    return order, sign, mp.nstr(score, digits), mp.nstr(margin, digits), flag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='+', help='positive scalar indices')
    parser.add_argument('--order', type=int, help='default floor(log log n), or zero below n=3')
    parser.add_argument('--digits', type=int, default=16, help='significant digits to display')
    args = parser.parse_args()
    if min(args.n) < 1 or args.digits < 2 or (args.order is not None and args.order < 0):
        parser.error('indices must be positive, order nonnegative, and digits at least 2')
    print('Numerical estimates. Margin = |score| - n^(-order/2). '
          'The flag criterion is asymptotic.')
    print('n order model_sign score margin flag')
    for n in args.n:
        print(n, *evaluate(n, args.order, args.digits))


if __name__ == '__main__':
    main()
