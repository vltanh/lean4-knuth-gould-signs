module

public import KnuthGould.PhaseTransfer
public import KnuthGould.RunTransfer

/-! The sign-transfer theorems here take a relative error estimate for
the actual Gould upper-semicircle coefficient at integer indices as input. -/
@[expose] public section

namespace KnuthGould.Contour
open Filter Real Saddle
open scoped Topology
noncomputable section

def scalarGaussianAmplitude (n : ℕ) : ℝ := 4*π*n.factorial*gaussianMagnitude n

/-- The contour approximation at integer indices. An error of order
sqrt(log n/n), or of order log n/n, more than suffices. -/
def IntegerGaussianApproximation : Prop :=
  Tendsto (fun n : ℕ => log (n:ℝ) *
    ‖upperCoefficient ‖upperAt n‖ n / gaussianTerm n - 1‖) atTop (𝓝 0)

theorem integerSineEstimate_of_gaussian_approximation (h : IntegerGaussianApproximation) :
    IntegerSineEstimate rho scalarGaussianAmplitude := by
  have hn : ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  constructor
  · filter_upwards [hn] with n hn
    have hp := gaussianMagnitude_pos (zero_lt_one.trans hn)
    unfold scalarGaussianAmplitude; positivity
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards [hn] with n hn
      exact mul_nonneg (log_nonneg hn.le) (abs_nonneg _)
    · filter_upwards [hn] with n hn
      have hp := zero_lt_one.trans hn
      have he := sine_error n (norm_pos_iff.mpr (upperAt_ne_zero n)) (gaussianTerm_ne_zero hp)
      rw [gaussianTerm_norm hp,gaussianTerm_sine hp] at he
      exact mul_le_mul_of_nonneg_left he (log_nonneg hn.le)

theorem scalar_wrong_sign_near_crossing (h : IntegerGaussianApproximation) {e : ℝ} (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, rho n * sin (gaussianPhase n) ≤ 0 →
      ∃ (t : ℝ) (k : ℤ), |t-n| ≤ e ∧ gaussianPhase t = k*π :=
  wrong_sign_near_crossing (integerSineEstimate_of_gaussian_approximation h) he

theorem scalar_change_iff_crossing_mark (h : IntegerGaussianApproximation) :
    ∀ᶠ n : ℕ in atTop, ChangeAt rho n ↔
      ∃ (t : ℝ) (j : ℤ), gaussianPhase t=j*π ∧ CrossingMark rho j t n :=
  change_iff_crossing_mark (integerSineEstimate_of_gaussian_approximation h)

theorem scalar_half_log_runs (h : IntegerGaussianApproximation) :
    ∃ (x : ℕ → ℝ) (m : ℕ → ℕ), Tendsto x atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, gaussianPhase (x j) = (j:ℝ)*π ∧
        CrossingMark rho (j:ℤ) (x j) (m j) ∧
        ∀ k, CrossingMark rho (j:ℤ) (x j) k → k=m j) ∧
      Tendsto (fun j => ((m (j+1):ℝ) - (m j:ℝ))/log (m j)) atTop (𝓝 (1/2:ℝ)) :=
  has_half_log_runs (integerSineEstimate_of_gaussian_approximation h)

theorem scalar_changeCount_bounded (h : IntegerGaussianApproximation) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(changeCount rho n:ℝ)-gaussianPhase n/π| ≤ C :=
  changeCount_bounded (integerSineEstimate_of_gaussian_approximation h)

theorem scalar_changeCount_limit (h : IntegerGaussianApproximation) :
    Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)*(changeCount rho n:ℝ)) atTop (𝓝 2) :=
  changeCount_limit (integerSineEstimate_of_gaussian_approximation h)

end
end KnuthGould.Contour
