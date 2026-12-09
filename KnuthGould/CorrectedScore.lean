module

public import KnuthGould.Contour

/-! Pointwise sign certificates for a finite correction to a complex contour model. -/

@[expose] public section

namespace KnuthGould.Contour

/-- Score in units of the leading magnitude, for a leading term T and multiplier S. -/
noncomputable def correctedScore (T S : ℂ) : ℝ := -(T*S).im / ‖T‖

/-- A complex error bound gives an interval for the actual scalar residual at every index. -/
theorem corrected_score_error (n : ℕ) {r : ℝ} (hr : 0 < r) {T : ℂ} (hT : T ≠ 0) (S : ℂ) :
    |rho n / (4*Real.pi*n.factorial*‖T‖) - correctedScore T S| ≤
      ‖upperCoefficient r n / T - S‖ := by
  let z := upperCoefficient r n
  have ht : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [residual_eq_im r hr n]
  change |(-4*Real.pi*n.factorial*z.im) / _ - -((T*S).im)/‖T‖| ≤ ‖z/T-S‖
  have h : (-4*Real.pi*n.factorial*z.im)/(4*Real.pi*n.factorial*‖T‖) -
      -((T*S).im)/‖T‖ = -((z-T*S).im/‖T‖) := by
    rw [Complex.sub_im]
    field_simp [ht.ne',hf.ne',Real.pi_ne_zero]
    ring
  rw [h, abs_neg, abs_div, abs_of_pos ht]
  calc
    _ ≤ ‖z-T*S‖ / ‖T‖ :=
      div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) ht.le
    _ = _ := by
      rw [← norm_div]
      congr 1
      field_simp [hT]

/-- If the model score clears its error bar, its strict sign is the actual sign. -/
theorem corrected_score_strict_sign (n : ℕ) {r : ℝ} (hr : 0 < r)
    {T S : ℂ} (hT : T ≠ 0) {err : ℝ}
    (hbound : ‖upperCoefficient r n / T - S‖ ≤ err) (hgap : err < |correctedScore T S|) :
    0 < rho n * correctedScore T S := by
  have he := (corrected_score_error n hr hT S).trans hbound
  have ht : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hden : 0 < 4*Real.pi*n.factorial*‖T‖ := by positivity
  rcases le_or_gt 0 (correctedScore T S) with hp | hn
  · rw [abs_of_nonneg hp] at hgap
    have hy : 0 < rho n / (4*Real.pi*n.factorial*‖T‖) := by linarith [(abs_le.mp he).1]
    exact mul_pos ((div_pos_iff_of_pos_right hden).1 hy)
      (((norm_nonneg _).trans hbound).trans_lt hgap)
  · rw [abs_of_neg hn] at hgap
    have hy : rho n / (4*Real.pi*n.factorial*‖T‖) < 0 := by linarith [(abs_le.mp he).2]
    have hneg : rho n < 0 := lt_of_not_ge (fun h => (not_lt_of_ge (div_nonneg h hden.le)) hy)
    exact mul_pos_of_neg_of_neg hneg hn

end KnuthGould.Contour
