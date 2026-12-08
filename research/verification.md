# Verification

The root `lake build` completed successfully on Lean 4.35.0-rc2 with the pinned mathlib revision. The remaining diagnostics were style lints about unused section variables and tactic syntax. The axiom audit of the following nine triangle and integral declarations reported only Lean’s `propext`, `Classical.choice`, and `Quot.sound`. None uses a project-specific axiom, an admitted proof, or native evaluation as a proof oracle.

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

The branch also contains a full proof draft for the spacing theorem and change count. `GouldScalarRuns.lean` states the unconditional conclusions in `scalar_half_log_spacing`, `scalar_all_changes`, `scalar_phase_count`, and `scalar_change_count_asymptotic`. The last two statements place the count within a bounded distance of the explicit phase divided by $\pi$ and give its asymptotic constant 2. The draft contains proof bodies for the saddle approximation, the passage to integer signs, and the treatment of exact zeros. The command `lake build GouldScalarRuns` checks this target with the pinned toolchain. Verification of this group is in progress. The checked scalar peak theorem above is independent of it.

To inspect a dependency list, first run `lake build`, then pass the desired declaration to Lean. For example:

```sh
lake env lean --stdin <<'LEAN'
import KnuthGould
#print axioms KnuthGould.eulerGompertz_exactly_two
#print axioms KnuthGould.Sharpness.all_degrees
LEAN
```

The [experiment instructions](experiments/README.md) document the finite GMP and Python checks. The 50,005,000 signs and the exhaustive minimality check over earlier heights were computed outside Lean. The [earlier manuscript](saddle-draft.md) gives the proposed complex-asymptotic results and their paper proofs.
