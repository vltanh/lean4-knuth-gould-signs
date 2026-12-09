"""Certify a Gould residual sign by numerical integration around the first complex saddle.

Uses 4-point Gauss–Legendre quadrature with an explicit eighth-derivative
bound, the sheet remainder bound, and MPFI outward rounding. See
research/contour-certificate.md for the finite inequalities.
"""

import argparse
import ctypes as C
from math import comb, factorial, isqrt

from certify_far_phase import Ball, complex_poly, enclose_saddle, get_exp, sign_or_unknown
from certify_phase import bind, constant_pi, pointer


mpfi_exp = bind("exp", pointer, pointer)


def exponential(x):
    out = Ball(x.bits)
    mpfi_exp(out.value, x.value)
    return out.checked()


def power(x, n):
    result = Ball(x.bits, 1)
    while n:
        if n % 2:
            result = result * x
        n //= 2
        if n:
            x = x*x
    return result


def eighth_derivative_bound(r, sigma, largest_real_part, window):
    # Touchard polynomials majorize the angular derivatives of exp(r exp(i theta)).
    touchard = [Ball(r.bits, 1)]
    magnitude = exponential(largest_real_part)
    derivatives = [Ball(r.bits, 0)]
    for k in range(1, 9):
        touchard.append(r * sum(comb(k-1, j)*touchard[j] for j in range(k)))
        derivatives.append(magnitude * touchard[k] / power(sigma, k))
    # The logarithm of the oscillatory integrand is stationary at v=0.
    derivatives[1] = window * derivatives[2]
    majorants = [Ball(r.bits, 1)]
    for k in range(8):
        majorants.append(sum(comb(k, j)*derivatives[j+1]*majorants[k-j] for j in range(k+1)))
    return majorants[8]


def gauss_rule(bits):
    a = (Ball(bits, 6)/5).unary("sqrt")
    b = Ball(bits, 30).unary("sqrt")
    nodes = []
    for sign in (-1, 1):
        x = ((3 + sign*2*a)/7).unary("sqrt")
        weight = (18 - sign*b)/36
        nodes += [(0-x, weight), (x, weight)]
    return nodes


def quadrature(panels, window, nodes, sample):
    halfwidth = window / panels
    total = Ball(window.bits, 0)
    for j in range(panels):
        center = (2*j + 1 - panels)*halfwidth
        for node, weight in nodes:
            total += weight * sample(center + halfwidth*node)
    return total * halfwidth


def certify(index, bits, width, max_panels):
    if index < 5 or width <= 0 or max_panels < 1:
        raise ValueError("need n >= 5, a positive window and at least one panel")
    if bits < index.bit_length():
        raise ValueError("precision must represent n exactly")
    n, window, pi = Ball(bits, index), Ball(bits, width), Ball(bits)
    constant_pi(pi.value)
    a, b, theta = enclose_saddle(n)
    r = (a*a+b*b).unary("sqrt")
    d = ((1+a)*(1+a)+b*b).unary("sqrt")
    sigma = (n*r).unary("sqrt")
    left, right = theta - window/sigma, theta + window/sigma
    if min(left.sign(), (pi/2-right).sign(), (r*left.unary("sin")-pi).sign(),
           (3*pi-r*right.unary("sin")).sign()) != 1:
        raise ValueError("window extends beyond the first sheet in the right quadrant")

    peak = n*a/(r*r)  # Re(exp(s)), since exp(s)=n/s
    scale = (n*d/(2*pi)).unary("sqrt")
    normalized_scale = scale/sigma

    def g(t):
        return exponential(r*t.unary("cos")) * (r*t.unary("sin")).unary("cos")

    # Sum positive exponential upper bounds; no interval max or sheet floor is needed.
    off = exponential(1-peak) + exponential(g(left)-peak) + exponential(g(right)-peak)
    if (r-3*pi).sign() > 0:
        ceiling = exponential((r*r-9*pi*pi).unary("sqrt"))
        off += exponential(ceiling-peak)
    sheet_bound = (r+pi)/(2*pi)
    arc_error = scale * (pi*sheet_bound*off + (1+r+pi)*exponential(0-peak)/2)

    d8 = eighth_derivative_bound(r, sigma, r*left.unary("cos"), window)
    error_factor = normalized_scale * d8 * (2*window) * factorial(4)**4 / (9*factorial(8)**3)
    nodes = gauss_rule(bits)
    phi = n*(theta+b/(r*r)) + (b/(1+a)).unary("atan")/2
    sine = phi.unary("sin")
    den = (1+a)*(1+a)+b*b
    cx, cy = complex_poly((1+a)/den, (0-b)/den, [-5,7,-1,0])
    c1x, c1y = (cx-2*a-3)/24, (cy-2*b)/24
    first = sine*(1+c1x/n) - phi.unary("cos")*c1y/n

    def sample(v):
        t = theta + v/sigma
        ex = exponential(r*t.unary("cos"))
        height = r*t.unary("sin")
        return exponential(ex*height.unary("cos")-peak) * (n*t-ex*height.unary("sin")).unary("sin")

    panels = min(32, max_panels)
    while True:
        score = normalized_scale * quadrature(panels, window, nodes, sample)
        error = arc_error + error_factor*power(2*window/panels, 8)
        margin = score.unary("abs") - error
        actual = sign_or_unknown(score) if sign_or_unknown(margin) == 1 else 0
        if actual or panels == max_panels:
            exponent = get_exp(C.byref(margin.value.left))-1 if actual else None
            return sign_or_unknown(sine), sign_or_unknown(first), actual, exponent, panels
        panels = min(2*panels, max_panels)


def main():
    opts = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    opts.add_argument("indices", type=int, nargs="+")
    opts.add_argument("--window", type=int, help="half-width in scaled angular coordinates")
    opts.add_argument("--bits", type=int, help="precision, by default bit_length(n)+96")
    opts.add_argument("--max-panels", type=int, default=2048)
    args = opts.parse_args()
    labels = {-1: "-", 0: "?", 1: "+"}
    for n in args.indices:
        bits = args.bits if args.bits is not None else n.bit_length()+96
        width = args.window if args.window is not None else 6+isqrt(2*n.bit_length())
        try:
            lead, first, sign, exponent, panels = certify(n, bits, width, args.max_panels)
        except (ArithmeticError, ValueError) as e:
            opts.exit(2, f"Abstained at n={n}: {e}\n")
        bound = f"  |rho_n|/(4*pi*n!*|T|) >= 2^({exponent})" if sign else ""
        print(f"n={n}  leading={labels[lead]}  first={labels[first]}  "
              f"residual={labels[sign]}  panels={panels}  V={width}  bits={bits}{bound}")


if __name__ == "__main__":
    main()
