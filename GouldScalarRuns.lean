module

public import KnuthGould.CorrectedCrossings
public import KnuthGould.UpperEstimate
public import KnuthGould.ModelIdentity
public import KnuthGould.RunTransferApplication

/-! Unconditional asymptotic spacing of the actual first-column sign changes. -/

@[expose] public section

namespace KnuthGould
open Real Filter Saddle SaddleWindow Contour
open Set
open scoped Topology
noncomputable section

theorem scalar_gaussian_approximation_real :
    Tendsto (fun x : ℝ => log x * ‖upperCoefficient (radius x) x / gaussianTerm x - 1‖)
      atTop (𝓝 0) := by
  have hray : ∀ y : ℝ, 0 ≤ y → ‖egf (y:ℂ)‖ ≤ 1 := by
    intro y hy
    simpa [egf_real, Real.norm_eq_abs] using Integral.solution_bounded y hy
  have he := UpperEstimate.centered_bound egf_derivative hray
  have hxr : ∀ᶠ x : ℝ in atTop, x ≤ radius x * exp (radius x) := by
    filter_upwards [arc_data] with x hx
    exact hx.2.2.2.2.2
  have hlim := DecayScale.rhs_rate radius_top hxr (radius_pow_div_sqrt 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact mul_nonneg (log_nonneg hx) (norm_nonneg _)
  · filter_upwards [he,ModelIdentity.gaussian_factor_eq_term,admissible,real_top.eventually_gt_atTop 0,
      eventually_gt_atTop (1:ℝ)] with x he hm hd ha hx
    have hp : 0 < (1+upperAt x).re := by change 0 < 1+(upperAt x).re; linarith
    have hpos : 0 < x := by linarith
    have hrad : 0 < radius x := by linarith [hd.1]
    have hfac := GaussianTail.factor_lower hpos hd.1 hp
    have hne : GaussianTail.factor (upperAt x) x ≠ 0 := norm_pos_iff.mp
      ((one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hpos hrad))).trans_le hfac)
    apply mul_le_mul_of_nonneg_left _ (log_nonneg hx.le)
    rw [←hm]
    exact (Relocation.relative_error (upperAt_ne_zero x) x hne).le.trans he

theorem scalar_gaussian_approximation : IntegerGaussianApproximation :=
  scalar_gaussian_approximation_real.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The logarithmic spacing of successive observed sign changes of Knuth's residual.
The mark is the first nonzero index bearing the new sign. -/
theorem scalar_half_log_spacing :
    ∃ (x : ℕ → ℝ) (m : ℕ → ℕ), Tendsto x atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, gaussianPhase (x j) = (j:ℝ)*π ∧
        CrossingMark rho (j:ℤ) (x j) (m j) ∧
        ∀ k, CrossingMark rho (j:ℤ) (x j) k → k=m j) ∧
      Tendsto (fun j => ((m (j+1):ℝ) - (m j:ℝ))/log (m j)) atTop (𝓝 (1/2:ℝ)) :=
  Contour.scalar_half_log_runs scalar_gaussian_approximation

theorem scalar_all_changes :
    ∀ᶠ n : ℕ in atTop, ChangeAt rho n ↔
      ∃ (t : ℝ) (j : ℤ), gaussianPhase t=j*π ∧ CrossingMark rho j t n :=
  Contour.scalar_change_iff_crossing_mark scalar_gaussian_approximation

/-- The first-column change marks, in order and without intervening changes. -/
theorem scalar_successive_spacing :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, m j < m (j + 1) ∧ ChangeAt rho (m j) ∧ ChangeAt rho (m (j + 1)) ∧
        ∀ k ∈ Ioo (m j) (m (j + 1)), ¬ ChangeAt rho k) ∧
      Tendsto (fun j => ((m (j + 1) : ℝ) - (m j : ℝ)) / log (m j)) atTop (𝓝 (1 / 2 : ℝ)) :=
  Saddle.successive_spacing (integerSineEstimate_of_gaussian_approximation
    scalar_gaussian_approximation)

theorem scalar_phase_count :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(changeCount rho n:ℝ)-gaussianPhase n/π| ≤ C :=
  Contour.scalar_changeCount_bounded scalar_gaussian_approximation

/-- Count transitions strictly before N, omitting all zero terms. -/
theorem scalar_change_count_asymptotic :
    Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)*(changeCount rho n:ℝ)) atTop (𝓝 2) :=
  Contour.scalar_changeCount_limit scalar_gaussian_approximation

end
end KnuthGould
