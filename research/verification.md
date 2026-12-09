# Lean verification

The [Challenge](../Palomar/Challenge.lean) covers the row sign theorem, the sharp
polynomial barrier results, the first-column change locations, gaps and counts, and
the signed peak rate. The [Solution](../Palomar/Solution.lean) proves the corresponding
statements from the library. The [axiom audit](../scripts/Audit.lean) checks every
library and Solution declaration, including private helpers, against Lean's standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main proof dependencies

| Role | Lean declarations |
| --- | --- |
| Identification of the critical slope | `KnuthGould.integral_eq_critical`, `KnuthGould.Integral.tends_classical_integral` |
| Linear crossings and exact witnesses | `KnuthGould.all_rows_polynomial_crossing_bound`, `KnuthGould.Sharpness.all_degrees`, `KnuthGould.integral_three_crossings` |
| Signed mass and coefficient peaks | `KnuthGould.Amplitude.signed_mass_rate`, `KnuthGould.CoefficientPeak.index_limit`, `KnuthGould.PointMass.central` |
| Contour bound and integer transfer | `KnuthGould.UpperEstimate.centered_bound`, `KnuthGould.scalar_gaussian_approximation_real`, `KnuthGould.scalar_successive_spacing`, `KnuthGould.scalar_phase_count` |

## Higher-order results

[Gaussian contractions](../KnuthGould/CorrectedCrossings.lean) proves identities for the
first saddle coefficients, the limits $\operatorname{Im}C_1\to-\pi/6$ and
$\operatorname{Im}C_2/\log x\to\pi/72$, and an integer-rounding consequence of an
ordered crossing bracket. [Coefficient arithmetic](../KnuthGould/StirlingCoefficients.lean)
verifies the integral polynomial recurrence and the Laurent coefficient vectors at orders
three and four. [Corrected scores](../KnuthGould/CorrectedScore.lean) converts a relative
contour bound into a sufficient strict-sign test. [Phase verdicts](../KnuthGould/PhaseVerdict.lean)
proves the sign comparisons given strict ordering on an arc shorter than $\pi$.
[Ratio residues](../KnuthGould/RatioResidues.lean) gives the relevant determinant residues
modulo 64 for the actual Bell and Gould rows.

The uniform higher-order contour error, ordering of the true and corrected phases,
subpolynomial comparison bounds and 2-adic interpolation are proved in the companion
manuscripts. The finite sign tables and the exclusion of earlier rows from attaining
three horizontal crossings use independent certificate replays.
[Manuscript](../docs/paper/knuth-gould-signs.md) · [Phase ordering](phase-brackets.md) ·
[2-adic argument](two-adic-zeros.md) · [Replays](experiments/README.md)
