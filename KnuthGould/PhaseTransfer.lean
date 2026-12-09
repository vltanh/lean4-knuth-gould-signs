module

public import KnuthGould.Contour

/-! An absolute sign-prediction error for the actual first column from a
complex approximation to its upper-semicircle coefficient. -/
@[expose] public section

namespace KnuthGould.Contour
open Real
noncomputable section

/-- Relative complex error bounds the absolute error of the normalized real
residual, including at indices close to a zero of the comparison sine. -/
theorem sine_error (n : ℕ) {r : ℝ} (hr : 0 < r) {T : ℂ} (hT : T ≠ 0) :
    |rho n / (4*Real.pi*n.factorial*‖T‖) - Real.sin (-T.arg)| ≤
      ‖upperCoefficient r n / T - 1‖ := by
  let z := upperCoefficient r n
  have ht : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hs : Real.sin T.arg = T.im / ‖T‖ := (eq_div_iff ht.ne').2 (by
    rw [mul_comm, Complex.norm_mul_sin_arg])
  rw [residual_eq_im r hr n, Real.sin_neg, hs]
  change |(-4 * Real.pi * n.factorial * z.im) / _ - -(_ / _)| ≤ ‖z/T-1‖
  calc
    _ = |(z-T).im| / ‖T‖ := by
      have heq : (-4*Real.pi*n.factorial*z.im)/(4*Real.pi*n.factorial*‖T‖) -
          -(T.im/‖T‖) = -((z-T).im/‖T‖) := by
        rw [Complex.sub_im]
        field_simp [ht.ne',hf.ne',Real.pi_ne_zero]; ring
      rw [heq,abs_neg,abs_div,abs_of_pos ht]
    _ ≤ ‖z-T‖ / ‖T‖ := div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) ht.le
    _ = _ := by rw [← norm_div, sub_div, div_self hT]

/-- A comparison value whose sine clears the error bars gives the true sign. -/
theorem sign_of_sine_margin (n : ℕ) {r : ℝ} (hr : 0 < r) {T : ℂ} (hT : T ≠ 0)
    (hgap : ‖upperCoefficient r n / T - 1‖ < |Real.sin (-T.arg)|) :
    0 < rho n * Real.sin (-T.arg) := by
  have he := sine_error n hr hT
  have hden : 0 < 4*Real.pi*n.factorial*‖T‖ := by
    have ht := norm_pos_iff.mpr hT; positivity
  rcases le_or_gt 0 (Real.sin (-T.arg)) with hp | hn
  · rw [abs_of_nonneg hp] at hgap
    have hy : 0 < rho n / (4*Real.pi*n.factorial*‖T‖) := by linarith [(abs_le.mp he).1]
    exact mul_pos ((div_pos_iff_of_pos_right hden).1 hy) ((norm_nonneg _).trans_lt hgap)
  · rw [abs_of_neg hn] at hgap
    have hy : rho n / (4*Real.pi*n.factorial*‖T‖) < 0 := by linarith [(abs_le.mp he).2]
    have hneg : rho n < 0 := lt_of_not_ge (fun h => (not_lt_of_ge (div_nonneg h hden.le)) hy)
    exact mul_pos_of_neg_of_neg hneg hn

end
end KnuthGould.Contour
