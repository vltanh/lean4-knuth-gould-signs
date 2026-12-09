# Sign patterns in Knuth's Gould triangle, in Lean 4

At the Euler–Gompertz slope, every row of the Gould triangle from row two contains one
positive and one negative block in cyclic order after zeros are deleted. This slope is
unique, and every ratio in row $n$ lies within $1/n$ of it. Down the first column, the
gap between successive changes is asymptotically $\tfrac12\log n$. The sharp
logarithmic peak rate relative to the Bell numbers is $-2\pi^2$ for each sign.
[Proof manuscript](docs/paper/knuth-gould-signs.md)

## Definitions

The Gould and Bell rows start at printed row two with $(1,1)$ and $(2,1)$.
Each successor starts on the right with the preceding left endpoint, then adds the
preceding entries from right to left. The residual at slope $t$ is
$A_{n,k}-tB_{n,k}$. The critical slope is
$\delta=\int_0^\infty e^{-v}/(1+v)\,dv$.
Lean row `n` has width `n + 2` and columns numbered from zero on the left.
[Shared definitions](KnuthGould/Defs.lean)

A strict change is a transition after zeros are deleted. A cyclic count also compares
the last and first surviving signs. The scalar first-column sequence uses
$\rho_0=-\delta$ and $\rho_1=1-\delta$. For $n\ge2$ it is the left residual
of printed row $n$. Knuth's printed row one contains $-\delta$.
[Scalar conventions](docs/paper/knuth-gould-signs.md#the-triangles-and-the-sign-question)

## Statements

[Challenge](Palomar/Challenge.lean) states the results using Mathlib and the shared
definitions. [Solution](Palomar/Solution.lean) proves them from the library.

| Theorem | In words |
| --- | --- |
| `cyclic_variation` | Each strict sign forms at most one circular block at any real slope. |
| `critical_cyclic_variation`, `unique_mixed_slope` | Exactly two cyclic changes occur in every row at the unique slope $\delta$. |
| `uniform_ratio_error` | Every valid Gould-to-Bell ratio is within the reciprocal row width of $\delta$. |
| `polynomial_crossing_bound`, `polynomial_crossing_sharp` | A degree-$d$ barrier permits at most $d+3$ crossings, attained at slope $5/8$ in every degree. |
| `critical_horizontal_crossings`, `critical_minimum_row` | At slope $\delta$, row 18 reaches three crossings at height 375, and row $d+4$ cannot attain the degree-$d$ bound. |
| `scalar_run_spacing`, `scalar_count_asymptotic` | Successive changes have gaps asymptotic to $\tfrac12\log n$, and the count strictly below $N$ is asymptotic to $2N/\log N$. |
| `scalar_signed_peak_rate`, `scalar_signed_peak_window` | The sharp normalized logarithmic rate is $-2\pi^2$ on each signed subsequence, with peaks of each sign in every sufficiently late multiplicative window of fixed fractional width. |

## How the proofs work

An excursion between two new entries supplies a signed witness in the gap of the
preceding row. The seed closes the cyclic argument. The positive Bell weights give
nested ratio enclosures, and a bounded solution of $f'=1+e^x f$ identifies their
limit with the integral. Finite differences remove a polynomial barrier. Newton
interpolation constructs the sharp examples.
[Row proof](research/exact-results.md) · [Sharpness](KnuthGould/Sharpness.lean)

For the scalar sequence, the entire generating function has an explicit increment
under translation by $2\pi i$. The leading Gaussian at the first upper saddle
approximates its normalized coefficients to $o(1/\log n)$. The saddle phase derivative
is asymptotic to $2\pi/\log n$, so only one integer sample can be uncertain near a
late crossing. Signed coefficient masses and localization of their largest terms give
the sharp peak rate.
[Spacing proof](research/phase-spacing.md) · [Peak proof](research/scalar-amplitude.md)

## Prior work

Knuth posed the sign question in connection with exercise 190 of §7.2.2.1 of
*The Art of Computer Programming*. Asakly and coauthors identified the scalar
ratio limit and gave an exponential error bound. Powers proved unbounded
oscillation of the scalar errors using the opposite sign convention.
[Knuth interview](https://doi.org/10.54550/ECA2021V1S1I9) ·
[Asakly et al., 2014](https://math.sun.ac.za/swagner/gould.pdf) ·
[Powers, 2026](https://arxiv.org/abs/2606.20721)

## Verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
python3 research/experiments/first_three.py
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The audit covers private declarations
in the library and the Solution. Comparator uses Bubblewrap and NanoDa.
[Registry metadata](Palomar/formalization.yaml) · [Comparator configuration](Palomar/comparator.json)

The [experiment instructions](research/experiments/README.md) cover exact row replays
and interval checks for the corrected phase. The higher-order contour estimates,
exceptional-set bounds and 2-adic zero bound have manuscript proofs. The
[verification scope](research/verification.md) lists the coefficient identities
and conditional phase comparisons checked in Lean.

## Layout

```text
KnuthGould.lean            Library entry point and public row theorems
KnuthGould/               Definitions, exact proofs and scalar estimates
GouldScalarRuns.lean      First-column spacing and count
Palomar/                  Challenge, Solution, Comparator and metadata
docs/paper/               Proof manuscript
research/                 Proof notes and certificate replays
scripts/                  Axiom audit and shared-definition sync
```

[Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
