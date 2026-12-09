# Verification

## Lean proofs

The [Challenge](../Palomar/Challenge.lean) covers the row sign theorem, the sharp
polynomial barrier results, the first-column change locations, gaps and counts, and
the signed peak rate. The [Solution](../Palomar/Solution.lean) proves the corresponding
statements from the library. The [axiom audit](../scripts/Audit.lean) checks every
library and Solution declaration, including private helpers, against Lean's standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

Run the checks from the repository root with the toolchain in
[lean-toolchain](../lean-toolchain). Comparator uses Bubblewrap.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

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
[Manuscript](paper/knuth-gould-signs.md) · [Phase ordering](../research/phase-brackets.md) ·
[2-adic argument](../research/two-adic-zeros.md)


## Arithmetic replays

The horizontal-crossing replay uses exact fractions to rule out earlier rows
and verify the row 18 witness. The first-column replay compares the certified
signs with the leading and first corrected phase predictions.

```sh
python3 research/experiments/first_three.py
python3 research/experiments/check_runs.py
```

The full triangular sign table uses exact C++ arithmetic with GMP. The
corrected-phase certificates use outward-rounded interval arithmetic.
[Commands and dependencies](../research/experiments/README.md)
