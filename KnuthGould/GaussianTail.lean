module

public import KnuthGould.LocalModel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.RCLike.Sqrt

/-! Whole-line normalization, principal phase and omitted tails for the
quadratic at a complex saddle. -/

@[expose] public section

namespace KnuthGould.GaussianTail

open Complex Real Set MeasureTheory Filter
noncomputable section

/-- Replacing a symmetric window by the whole-line Gaussian, with both tails
estimated together. Any positive lower bound for the quadratic's real part works. -/
theorem tails {b : ℂ} {a L : ℝ} (ha : 0 < a) (hab : a ≤ b.re) (hL : 0 ≤ L) :
    ‖(∫ u in -L..L, Complex.exp (-b * (u:ℂ)^2)) - Complex.sqrt (π / b)‖ ≤
      Real.exp (-(a/2)*L^2) * √(π/(a/2)) := by
  let f := fun u : ℝ => Complex.exp (-b * (u:ℂ)^2)
  let g := fun u : ℝ => Real.exp (-(a/2)*u^2)
  let K := Real.exp (-(a/2)*L^2)
  have hi : Integrable f := integrable_cexp_neg_mul_sq (ha.trans_le hab)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by linarith : 0 < a/2)
  have hfull : (∫ u, f u) = Complex.sqrt (π / b) := by
    simpa [f, Complex.sqrt] using integral_gaussian_complex (ha.trans_le hab)
  have hk : Integrable (fun u => K*g u) := hg.const_mul K
  have hwin : -L ≤ L := by linarith
  let S := (Ioc (-L) L)ᶜ
  have ht : ‖∫ u in S, f u‖ ≤ ∫ u in S, K*g u := by
    apply norm_integral_le_of_norm_le hk.integrableOn
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc.compl : MeasurableSet S)] with u hu
    have ho : u ≤ -L ∨ L ≤ u := by
      change ¬ (-L < u ∧ u ≤ L) at hu
      by_cases hl : -L < u
      · exact Or.inr (le_of_not_ge (fun hh => hu ⟨hl,hh⟩))
      · exact Or.inl (le_of_not_gt hl)
    have hs : L^2 ≤ u^2 := by
      rcases ho with h | h
      · nlinarith [mul_nonneg (show 0 ≤ -u-L by linarith) (show 0 ≤ -u+L by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u+L by linarith)]
    dsimp [f, K, g]
    rw [norm_cexp_neg_mul_sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg u), mul_le_mul_of_nonneg_left hs ha.le]
  have he : (∫ u in S, f u) = (∫ u, f u) - ∫ u in Ioc (-L) L, f u :=
    setIntegral_compl measurableSet_Ioc hi
  change ‖(∫ u in -L..L, f u) - _‖ ≤ _
  rw [← hfull, intervalIntegral.integral_of_le hwin, norm_sub_rev, ← he]
  calc
    _ ≤ ∫ u in S, K*g u := ht
    _ ≤ ∫ u, K*g u := setIntegral_le_integral hk (Eventually.of_forall fun u =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by rw [integral_const_mul]; exact congrArg (K * ·) (integral_gaussian _)

/-- Principal square-root normalization for the saddle quadratic. -/
def factor (s : ℂ) (n : ℝ) : ℂ := Complex.sqrt ((2*π)/(n*(1+s)))

theorem integral_eq_factor {n : ℝ} {s : ℂ} (hn : 0 < n) (hs : 0 < 1+s.re) :
    (∫ u : ℝ, Complex.exp (-(n*(1+s)/2) * (u:ℂ)^2)) = factor s n := by
  have hb : 0 < (((n:ℂ)*(1+s)/2):ℂ).re := by
    simp [Complex.mul_re]; positivity
  rw [integral_gaussian_complex hb]
  unfold factor Complex.sqrt
  congr 1
  · rw [div_div_eq_mul_div]
    ring
  · simp

/-- The magnitude of the whole-line factor uses the ordinary positive real
square root. -/
theorem factor_norm (s : ℂ) {n : ℝ} (hn : 0 < n) :
    ‖factor s n‖ = √((2*π)/(n*‖1+s‖)) := by
  unfold factor Complex.sqrt
  rw [← show (((1/2 : ℝ) : ℂ)) = (2 : ℂ)⁻¹ by norm_num, Complex.norm_cpow_real,
    ← Real.sqrt_eq_rpow]
  congr 1
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, abs_of_pos pi_pos]

/-- A positive lower bound for the Gaussian magnitude on the same scale as
the local error estimates. -/
theorem factor_lower_pi {s : ℂ} {n : ℝ} (hn : 0 < n) (hr : 1 ≤ ‖s‖) (hs : 1+s ≠ 0) :
    √π / √(n*‖s‖) ≤ ‖factor s n‖ := by
  rw [factor_norm s hn, ← Real.sqrt_div pi_pos.le]
  apply Real.sqrt_le_sqrt
  have h₁ : ‖1+s‖ ≤ 2*‖s‖ := calc
    _ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_add_le _ _
    _ ≤ _ := by simp; linarith
  apply (div_le_div_iff₀ (mul_pos hn (by linarith)) (mul_pos hn (norm_pos_iff.mpr hs))).2
  nlinarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg pi_pos.le hn.le)]

/-- The whole-line factor dominates the unit Gaussian scale. -/
theorem factor_lower {s : ℂ} {n : ℝ} (hn : 0 < n) (hr : 1 ≤ ‖s‖)
    (hs : 0 < (1+s).re) : 1/√(n*‖s‖) ≤ ‖factor s n‖ := by
  have hne : 1+s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hpi : 1 ≤ √π := by
    rw [Real.le_sqrt (by norm_num) pi_pos.le]
    linarith [Real.two_le_pi]
  exact (div_le_div_of_nonneg_right hpi (Real.sqrt_nonneg _)).trans (factor_lower_pi hn hr hne)

private theorem sqrt_arg {z : ℂ} (hz : z ≠ 0) : z.sqrt.arg = z.arg/2 := by
  rw [sqrt_eq_exp hz]
  have him : (Complex.log z / 2).im = z.arg/2 := by simp [Complex.log_im]
  have hl := z.neg_pi_lt_arg
  have hr := z.arg_le_pi
  have hlog := Complex.log_exp (x := Complex.log z / 2) (by rw [him]; linarith [pi_pos])
    (by rw [him]; linarith [pi_pos])
  rw [← Complex.log_im, hlog, him]

/-- The Gaussian factor contributes exactly minus half the argument of `1+s`. -/
theorem factor_arg {s : ℂ} {n : ℝ} (hn : 0 < n) (hs : 0 < 1+s.re) :
    (factor s n).arg = -(1+s).arg/2 := by
  have hpos : 0 < (2*π/n) := by positivity
  have he : ((2*π)/(n*(1+s)) : ℂ) = ((2*π/n : ℝ) : ℂ)*(1+s)⁻¹ := by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hq : (1+s : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne : (1+s).arg ≠ π := by
    have h := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (1+s).re by simpa using hs)))
    intro h'
    rw [h', abs_of_pos pi_pos] at h
    linarith [pi_pos]
  unfold factor
  rw [he, sqrt_arg (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (inv_ne_zero hq)),
    Complex.arg_real_mul _ hpos, Complex.arg_inv]
  simp [hne]

/-- Polar form of the product with a saddle action. For
`w = n (s⁻¹ − log s)` the angle here is the negative unwrapped model phase. -/
theorem action_polar (w s : ℂ) {n : ℝ} (hn : 0 < n) (hs : 0 < 1+s.re) :
    Complex.exp w * factor s n =
      ((Real.exp w.re * ‖factor s n‖ : ℝ) : ℂ) *
        Complex.exp (((w.im - (1+s).arg/2 : ℝ) : ℂ)*I) := by
  have hw : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ)*Complex.exp (w.im*I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hF := Complex.norm_mul_exp_arg_mul_I (factor s n)
  rw [factor_arg hn hs] at hF
  calc
    _ = (((Real.exp w.re : ℝ) : ℂ)*Complex.exp (w.im*I)) *
        ((‖factor s n‖ : ℂ)*Complex.exp (((-(1+s).arg/2 : ℝ) : ℂ)*I)) := by rw [hw, hF]
    _ = _ := by
      rw [show w.im - (1+s).arg/2 = w.im + (-(1+s).arg/2) by ring]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring

/-- In Gaussian units the two omitted tails have size at most
`sqrt(8π) exp(-n r L²/8)`, where `r = |s|`. -/
theorem normalized_tails {s : ℂ} {n L : ℝ} (hn : 0 < n) (hr : 0 < ‖s‖)
    (hL : 0 ≤ L) (hq : ‖s‖ ≤ 2*(1+s.re)) :
    ‖(∫ u in -L..L, Complex.exp (-(n*(1+s)/2) * (u:ℂ)^2)) - factor s n‖ /
      (1/√(n*‖s‖)) ≤ √(8*π) * Real.exp (-n*‖s‖*L^2/8) := by
  have hb : n*‖s‖/4 ≤ (((n:ℂ)*(1+s)/2):ℂ).re := by
    simp [Complex.mul_re]
    nlinarith [mul_le_mul_of_nonneg_left hq hn.le]
  have h := tails (a := n*‖s‖/4) (by positivity) hb hL
  have hfactor : Complex.sqrt ((π : ℂ)/(n*(1+s)/2)) = factor s n := by
    unfold factor
    congr 1
    rw [div_div_eq_mul_div]
    ring
  rw [hfactor] at h
  rw [div_div_eq_mul_div, div_one]
  refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq ?_
  have h₁ : -(n*‖s‖/4/2)*L^2 = -n*‖s‖*L^2/8 := by ring
  have h₂ : π/(n*‖s‖/4/2) = (8*π)/(n*‖s‖) := by field_simp; ring
  rw [h₁, h₂, Real.sqrt_div (by positivity : 0 ≤ 8*π)]
  field_simp [(Real.sqrt_pos.mpr (mul_pos hn hr)).ne']

/-- The actual nonlinear saddle integrand, truncated to its local window,
approximates the complex whole-line Gaussian with explicit error terms. -/
theorem integrated_saddle {s : ℂ} {n L : ℝ} (hs : s*Complex.exp s = n) (hn : 0 < n)
    (hr : 1 ≤ ‖s‖) (hL : 0 ≤ L) (hw : ‖s‖*L ≤ 1) (hq : ‖s‖ ≤ 2*(1+s.re))
    (hsmall : (5 * Real.exp 1 * n * ‖s‖^2)*L^3 ≤ 1) :
    ‖(∫ u in -L..L, Complex.exp (Complex.exp (LocalModel.orbit s u) -
        Complex.exp s - (I*n)*u)) - factor s n‖ / (1/√(n*‖s‖)) ≤
      160*Real.exp 1*√(‖s‖/n) + √(8*π)*Real.exp (-n*‖s‖*L^2/8) := by
  have h₁ := LocalModel.saddle_window hs hn hr hL hw hq hsmall
  have h₂ := normalized_tails hn (by linarith : 0 < ‖s‖) hL hq
  let Q := ∫ u in -L..L, Complex.exp (-(n*(1+s)/2) * (u:ℂ)^2)
  refine (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ Q _) (by positivity)).trans ?_
  rw [add_div]
  exact add_le_add h₁ h₂

end
end KnuthGould.GaussianTail
