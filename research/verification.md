# Verification

The root `lake build` completed successfully on Lean 4.35.0-rc2 with the pinned mathlib revision. The remaining diagnostics were style lints about unused section variables and tactic syntax. The successful axiom audit of the following nine declarations reported only Lean’s `propext`, `Classical.choice`, and `Quot.sound`. None uses a project-specific axiom, an admitted proof, or native evaluation as a proof oracle.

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

To inspect a dependency list, first run `lake build`, then pass the desired declaration to Lean. For example:

```sh
lake env lean --stdin <<'LEAN'
import KnuthGould
#print axioms KnuthGould.eulerGompertz_exactly_two
#print axioms KnuthGould.Sharpness.all_degrees
LEAN
```

The [experiment instructions](experiments/README.md) document the finite GMP and Python checks. The 50,005,000 signs and the exhaustive minimality check over earlier heights were computed outside Lean. The [earlier manuscript](saddle-draft.md) gives the proposed complex-asymptotic results and their paper proofs.
