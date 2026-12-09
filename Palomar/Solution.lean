module

public import KnuthGould

/-! Proofs of the statements in the standalone Challenge. -/

public section

namespace KnuthGouldChallenge

open KnuthGould KnuthGould.Contour KnuthGould.Saddle Filter Real Set
open scoped Topology

noncomputable section

/-- Printed row four in left-to-right order. -/
theorem printed_row_four :
    List.ofFn (fun k : Fin 4 => (gould 2 k : ℚ)) = [9, 6, 4, 3] ∧
    List.ofFn (fun k : Fin 4 => (bell 2 k : ℚ)) = [15, 10, 7, 5] := by decide +kernel

/-- The usual improper integral for the Euler–Gompertz constant. -/
theorem euler_gompertz_integral :
    Tendsto (fun y : ℝ => ∫ v in (0 : ℝ)..y, exp (-v) / (1 + v)) atTop (𝓝 Integral.delta) := Integral.tends_classical_integral

/-- At every real slope, the strict signs form at most one block of each sign on a circle. -/
theorem cyclic_variation (t : ℝ) (n : ℕ) :
    ¬ AlternatingFour (n + 2) (residual t n) := residual_no_alternating_four t n

/-- At the integral slope, the maximal even alternating subsequence has length two. -/
theorem critical_cyclic_variation (n : ℕ) :
    CyclicSamples (n + 2) 1 (residual Integral.delta n) ∧
    ∀ q : ℕ, 2 ≤ q → ¬ CyclicSamples (n + 2) q (residual Integral.delta n) := eulerGompertz_exactly_two n

/-- The integral is the unique slope with both strict signs in every printed row from row two. -/
theorem unique_mixed_slope (t : ℝ) :
    (∀ n, (∃ k < n + 2, residual t n k < 0) ∧
      (∃ k < n + 2, 0 < residual t n k)) ↔ t = Integral.delta := eulerGompertz_unique t

/-- All ratios in a row of width `n + 2` are within its reciprocal width of the integral. -/
theorem uniform_ratio_error (n k : ℕ) (hk : k < n + 2) :
    |(gould n k : ℝ) / bell n k - Integral.delta| ≤ 1 / ((n : ℝ) + 2) := eulerGompertz_uniform_error n k hk

/-- Subtracting a degree-`d` polynomial allows at most `d + 3` strict linear crossings. -/
theorem polynomial_crossing_bound (t : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    ¬ Crosses (n + 2) (P.natDegree + 4) (fun k => residual t n k - P.eval (k : ℝ)) := all_rows_polynomial_crossing_bound t P n

/-- A rational barrier attains the degree bound at slope `5 / 8` on the shortest possible row. -/
theorem polynomial_crossing_sharp (d : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree = d ∧
      Crosses (d + 4) (d + 3) (fun k => residual (5 / 8 : ℚ) (d + 2) k - P.eval (k : ℚ)) := Sharpness.all_degrees d

/-- Printed row eighteen crosses height 375 three times at the Euler–Gompertz slope. -/
theorem critical_horizontal_crossings :
    Crosses 18 3 (fun k => residual Integral.delta 16 k - 375) := integral_three_crossings

/-- At the integral slope, row `d + 4` cannot attain the polynomial crossing bound. -/
theorem critical_minimum_row (P : Polynomial ℝ) :
    ¬ Crosses (P.natDegree + 4) (P.natDegree + 3)
      (fun k => residual Integral.delta (P.natDegree + 2) k - P.eval (k : ℝ)) := by
  rw [integral_eq_critical]
  exact Sharp.critical_minimum_row_obstruction P

/-- The first saddle has positive real part eventually and satisfies the first upper branch equation. -/
theorem first_upper_saddle :
    ∀ᶠ x : ℝ in atTop, 0 < (upperAt x).re ∧
      upperAt x + Complex.log (upperAt x) = (log x : ℂ) + (2 * π : ℝ) * Complex.I := by
  filter_upwards [saddleAt_equations, Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)]
    with x he hx
  exact ⟨abscissa_pos (zero_lt_one.trans_le (parameter_spec hx).1), he.1⟩

/-- Late first-column changes are exactly the marks in the phase crossing brackets. -/
theorem scalar_change_brackets :
    ∀ᶠ n : ℕ in atTop, ChangeAt rho n ↔
      ∃ (t : ℝ) (j : ℤ), gaussianPhase t = j * π ∧ CrossingMark rho j t n := scalar_all_changes

/-- Successive first-column change marks have asymptotically half-logarithmic gaps. -/
theorem scalar_run_spacing :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, m j < m (j + 1) ∧ ChangeAt rho (m j) ∧ ChangeAt rho (m (j + 1)) ∧
        ∀ k ∈ Ioo (m j) (m (j + 1)), ¬ ChangeAt rho k) ∧
      Tendsto (fun j => ((m (j + 1) : ℝ) - (m j : ℝ)) / log (m j)) atTop (𝓝 (1 / 2 : ℝ)) := scalar_successive_spacing

/-- Counting changes strictly before the index agrees with the comparison phase up to bounded error. -/
theorem scalar_phase_count_bounded :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(changeCount rho n : ℝ) - gaussianPhase n / π| ≤ C := scalar_phase_count

/-- The number of changes strictly before `n` is asymptotic to `2 * n / log n`. -/
theorem scalar_count_asymptotic :
    Tendsto (fun n : ℕ => log (n : ℝ) / n * (changeCount rho n : ℝ)) atTop (𝓝 2) := scalar_change_count_asymptotic

/-- The sharp logarithmic peak rate is the same on each strict-sign subsequence. -/
theorem scalar_signed_peak_rate (s : ℝ) (hs : |s| = 1) :
    Filter.limsup (scalarPeakValue s)
      (atTop ⊓ Filter.principal {n : ℕ | 0 < s * rho n}) = -(2 * π ^ 2) := signed_scalar_peak_limsup hs

/-- Any fixed multiplicative window eventually contains peaks of each specified sign. -/
theorem scalar_signed_peak_window (s ε b : ℝ) (hs : |s| = 1) (hε : 0 < ε)
    (hb : b < -(2 * π ^ 2)) :
    ∀ᶠ N : ℕ in atTop, ∃ n ≥ N, (n : ℝ) ≤ (1 + ε) * N ∧
      0 < s * rho n ∧ b < (log (n : ℝ)) ^ 2 / n * log (s * rho n / BellReference.scalar n) := PeakLower.signed_window hs hε hb

end

end KnuthGouldChallenge
