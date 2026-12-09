# Verification

Both `lake build` and `lake build GouldScalarRuns` passed with Lean 4.35.0-rc2 and the pinned mathlib revision. Some modules produce style lints about tactic syntax or unused variables. Lean also compiled the complete `GouldScalarRuns.lean` theorem file without warnings. The two audit scripts inspected 45 declarations, including the row theorem, signed peak rate, first-column run spacing, and change count. The audits report only Lean’s standard axioms `propext`, `Classical.choice`, and `Quot.sound` across these declarations.

| Declaration | What it checks |
| --- | --- |
| `KnuthGould.integral_eq_critical` | Equality of the recursively isolated parameter and the integral |
| `KnuthGould.eulerGompertz_exactly_two` | Exactly two cyclic sign changes on every row from row 2 |
| `KnuthGould.eulerGompertz_unique` | Only that parameter has both signs on every row |
| `KnuthGould.eulerGompertz_uniform_error` | All ratios in row $n$ are within $1/n$ of the integral |
| `KnuthGould.all_rows_polynomial_crossing_bound` | Upper bound of $d+3$ for every degree-$d$ barrier |
| `KnuthGould.Sharpness.all_degrees` | Construction attaining the bound for every degree |
| `KnuthGould.integral_three_crossings` | Three crossings on row 18 at height 375 |
| `KnuthGould.Sharp.critical_minimum_row_obstruction` | The minimal candidate row cannot attain the degree bound at the integral slope |
| `KnuthGould.Integral.tends_classical_integral` | Convergence of the usual Euler–Gompertz integral in the variable $v$ |

## First-column analysis

The scalar residual in Lean is `Contour.rho`. Its values at orders 0 and 1 are $-\delta$ and $1-\delta$, and from order 2 it is the left entry in the corresponding printed row. The formal Bell denominator is `BellReference.scalar`.

| Declaration in the `KnuthGould` namespace | Mathematical content |
| --- | --- |
| `Contour.residual_series`, `Contour.residual_eq_sin` | The entire EGF has the actual residuals as Taylor coefficients. An upper-semicircle integral gives their signed values exactly at every integral order. |
| `Localization.periodJump`, `Localization.circle_bound` | Exact translation by $2\pi i$ and an explicit uniform bound on each circle. |
| `Amplitude.signed_mass_rate` | For either sign, the logarithmic growth of its positive-coefficient mass relative to the Bell EGF has the sharp constant $-2\pi^2$. |
| `BellReference.dobinski`, `PointMass.central` | Dobiński's formula for the triangle's Bell numbers and an explicit lower bound at the positive Bell saddle. |
| `CoefficientPeak.peak_rate`, `CoefficientPeak.index_limit` | The maximum individual weighted coefficient has the same rate as its sum, and its index is asymptotic to $r e^r$. |
| `signed_scalar_peak_limsup`, `PeakLower.signed_window` | Exact $-2\pi^2$ limsup on each signed subsequence of the actual residuals divided by the actual Bell numbers. Every sufficiently late multiplicative interval contains an excursion of each sign as close to this rate as prescribed. |
| `Saddle.gaussianLogRatio_limit`, `Saddle.gaussianPhase_deriv_limit` | At the first nonreal saddle, the Gaussian model has the sharp amplitude penalty and its explicit phase satisfies $(\log x)\Phi'(x)\to 2\pi$. |
| `LocalModel.saddle_window` | An explicit finite-window integral bound controls the Taylor error for the actual saddle exponent. |
| `ArcLoss.off_window`, `SaddleWindow.admissible` | The bounds cover the entire discarded part of the upper semicircle. The explicit window around the first complex saddle meets the hypotheses of the local expansion. |
| `GaussianTail.integrated_saddle`, `GaussianTail.factor_arg` | Both Gaussian tails and the nonlinear central error are controlled together. The complex square root has the phase used in the sign calculation. |
| `UpperEstimate.centered_bound`, `DecayScale.rhs_rate` | The entire upper semicircle has an explicit relative error from the leading Gaussian. That error times $\log x$ tends to zero. |
| `Saddle.change_iff_crossing_mark`, `Saddle.has_half_log_runs`, `Saddle.changeCount_limit` | A normalized sine approximation with error $o(1/\log n)$ yields all successive changes, half-logarithmic run lengths, and the count asymptotic. |

The [amplitude manuscript](scalar-amplitude.md) explains the transfer between radii and integer coefficients. The [phase manuscript](phase-spacing.md) explains how an integer saddle estimate implies the observed spacing, including at a possible exact zero.

### First-column spacing formalization

Lean checked the unconditional declarations in `GouldScalarRuns.lean`. The estimates in the table above give `scalar_gaussian_approximation_real` for the actual Gould contour. The theorems `scalar_all_changes` and `scalar_half_log_spacing` cover every sufficiently late change of the original residual, with zero terms omitted. The theorems `scalar_phase_count` and `scalar_change_count_asymptotic` bound the difference between the count and $\Phi(N)/\pi$ and give its asymptotic constant 2.

Use `lake build GouldScalarRuns` for the sign-run target, then `lake env lean research/ScalarRunAudit.lean` to inspect nineteen declarations covering run spacing, the first corrections, coefficient arithmetic, the contour sign transfer, and the trivalent sign comparisons. The exact proper-coefficient maxima use no axioms. The remaining declarations in this audit use only the standard Lean axioms listed above. Use `lake build` and `lake env lean research/Audit.lean` for the row, amplitude, and saddle declarations. The density, arcsine distribution, and quantitative exceptional-set bound remain manuscript results.

To inspect a dependency list, first run `lake build`, then pass the desired declaration to Lean. For example:

```sh
lake env lean --stdin <<'LEAN'
import KnuthGould
#print axioms KnuthGould.eulerGompertz_exactly_two
#print axioms KnuthGould.Sharpness.all_degrees
LEAN
```

The [experiment instructions](experiments/README.md) document the finite GMP and Python checks. The 50,005,000 signs and the exhaustive minimality check over earlier heights were computed outside Lean. The [earlier manuscript](saddle-draft.md) gives the proposed complex-asymptotic results and their paper proofs.

## First-correction and higher-order results

`GouldCorrectedCrossings.lean` checks the first two Gaussian contraction polynomials, their rational decompositions, the limits $\operatorname{Im}C_1\to-\pi/6$ and $\operatorname{Im}C_2/\log x\to\pi/72$, and the integer rounding consequence of an ordered pair of crossings. It is imported by `GouldScalarRuns`. The separate `GouldRatioResidues` module proves the twelve determinant residues modulo 64 for the actual Bell and Gould rows. The remaining finite degree counts used in the 2-adic argument were checked by `verify_ratio_gaps.py`.

`GouldCorrectedScore.lean` proves directly from the exact coefficient identity that an error bound on $Z/T-S$ encloses the normalized scalar residual around the score of $S$. It proves equality of strict signs when the score clears this error. `GouldStirlingCoefficients.lean` checks the integral polynomial recurrence, full Laurent coefficient vectors at orders three and four, and the largest proper coefficients at orders one through four.

`GouldPhaseVerdict.lean` proves both trivalent sign comparisons from strict phase ordering on an arc shorter than π, including the cases in which a sine is zero.

The explicit contour bounds, the ordering of the model phases relative to the true one, and the polynomial-time comparison with subpolynomially many undecided rows have manuscript proofs. The three interval scripts give reproducible computations. [Effective contour estimate](effective-phase.md) · [Ordering proof](phase-brackets.md) · [Decision theorem](deciding-the-first-correction.md).

The uniform second-order contour estimate, the $1/(36j^2)$ mismatch window, its lattice-point count, the growing-order rule and its sparse exceptions, and the 2-adic equality bound have paper proofs. Their full analytic and arithmetic proofs have yet to be checked in Lean. The interval comparison through 100,000,000 and the Dobiński series certificate run independently of Lean. [Contiguous certificate](experiments/contiguous-first-correction.md) · [Uniform error and one-sided test](moderate-bound.md). [Corrected crossings](corrected-crossings.md) · [Subpolynomial exceptions](sparse-crossings.md) · [2-adic argument](two-adic-zeros.md) · [Finite rational rule](series-signs.md).
