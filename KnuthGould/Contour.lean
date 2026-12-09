module

public import KnuthGould.Entire

/-! The normalized upper semicircle integral interpolates the actual residuals. -/

@[expose] public section

namespace KnuthGould.Contour

open Complex Real Set
open scoped ComplexConjugate

noncomputable section

/-- Angular integrand, including the inverse radius power. -/
def angular (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  egf (circleMap 0 r θ) / (circleMap 0 r θ)^n

private theorem angular_continuous (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Continuous (angular r n) :=
  (egf_entire.continuous.comp (continuous_circleMap 0 r)).div
    ((continuous_circleMap 0 r).pow n) (fun _ => pow_ne_zero _ (circleMap_ne_center hr.ne'))

private theorem angular_reflect (r : ℝ) (n : ℕ) (θ : ℝ) :
    angular r n (2 * π - θ) = conj (angular r n θ) := by
  rw [show 2 * π - θ = -θ + 2 * π by ring]
  simp only [angular, periodic_circleMap 0 r (-θ), map_div₀, map_pow, ← egf_conj,
    conj_circleMap_zero]

theorem fourier_integral (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∫ θ in 0..2*π, angular r n θ) = 2 * (π : ℂ) / n.factorial * rho n := by
  have h := cauchy_residual r hr n
  have he (θ : ℝ) :
      deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ)^(n+1)) * egf (circleMap 0 r θ)) =
        I * angular r n θ := by
    rw [deriv_circleMap, smul_eq_mul, angular, pow_succ]
    have hz : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    field_simp [hz]
  rw [circleIntegral] at h
  simp_rw [he] at h
  rw [intervalIntegral.integral_const_mul] at h
  apply mul_left_cancel₀ I_ne_zero
  rw [h]
  ring

/-- Upper-half coefficient identity at every order, with arbitrary positive radius. -/
theorem upper_integral_re (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∫ θ in 0..π, angular r n θ).re = π / n.factorial * rho n := by
  have hmirror : (∫ θ in π..2*π, angular r n θ) = conj (∫ θ in 0..π, angular r n θ) := by
    calc
      _ = ∫ θ in 0..π, angular r n (2*π-θ) := by
        rw [intervalIntegral.integral_comp_sub_left]
        ring_nf
      _ = _ := by simp_rw [angular_reflect, intervalIntegral.intervalIntegral_conj]
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    ((angular_continuous r hr n).intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    ((angular_continuous r hr n).intervalIntegrable (μ := MeasureTheory.volume) π (2*π))
  rw [hmirror, fourier_integral r hr n, Complex.add_conj] at hsum
  have hcast : 2 * (π : ℂ) / n.factorial * rho n =
      ((2 * π / n.factorial * rho n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast] at hsum
  have hh := congrArg Complex.re hsum
  simp at hh
  linear_combination hh / 2

/-- A semicircle interpolation for real orders. At integral orders its imaginary
part recovers the actual residual. The radius is a free positive parameter. -/
def upperCoefficient (r x : ℝ) : ℂ :=
  (((r ^ (-x) / (4 * π^2) : ℝ) : ℂ) * (-I)) *
    ∫ θ in 0..π, egf (circleMap 0 r θ) * Complex.exp (-(x * θ : ℝ) * I)

/-- Continuity also holds along any continuous choice of positive radius. -/
theorem upperCoefficient_continuous {r : ℝ → ℝ} (hc : Continuous r) (hp : ∀ x, 0 < r x) :
    Continuous (fun x => upperCoefficient (r x) x) := by
  have hpow := hc.rpow continuous_id.neg (fun x => Or.inl (hp x).ne')
  have hin : Continuous (fun x : ℝ => ∫ θ in 0..π,
      egf (circleMap 0 (r x) θ) * Complex.exp (-(x * θ : ℝ) * I)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry circleMap
    have hF := egf_entire.continuous
    fun_prop
  exact (((Complex.continuous_ofReal.comp (hpow.div_const _)).mul continuous_const).mul hin)

private theorem angular_factor (r : ℝ) (n : ℕ) (θ : ℝ) :
    angular r n θ = ((r^n : ℝ) : ℂ)⁻¹ *
       (egf (circleMap 0 r θ) * Complex.exp (-((n : ℝ) * θ : ℝ) * I)) := by
  unfold angular
  rw [circleMap_zero_pow, circleMap_zero (r^n), neg_mul, Complex.exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem residual_eq_im (r : ℝ) (hr : 0 < r) (n : ℕ) :
    rho n = -4 * π * n.factorial * (upperCoefficient r n).im := by
  let J := ∫ θ in 0..π, egf (circleMap 0 r θ) * Complex.exp (-((n : ℝ) * θ : ℝ) * I)
  have ha : (∫ θ in 0..π, angular r n θ) = ((r^n : ℝ) : ℂ)⁻¹ * J := by
    unfold J
    simp_rw [angular_factor, intervalIntegral.integral_const_mul]
  have hh := upper_integral_re r hr n
  rw [ha, ← Complex.ofReal_inv] at hh
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
  change rho n = -4 * π * n.factorial *
      ((((r ^ (-(n:ℝ)) / (4 * π^2) : ℝ) : ℂ) * (-I)) * J).im
  rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, zero_add, mul_neg, mul_one, add_zero, neg_mul]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have e : π / n.factorial * rho n = (r^n)⁻¹ * J.re := hh.symm
  calc
    _ = (π / n.factorial * rho n) * (n.factorial / π) := by field_simp [hf, Real.pi_ne_zero]
    _ = _ := by rw [e]; field_simp [hr.ne', hf, Real.pi_ne_zero]

/-- Exact sine law with the principal phase; valid even when the integral vanishes. -/
theorem residual_eq_sin (r : ℝ) (hr : 0 < r) (n : ℕ) :
    rho n = 4 * π * n.factorial * ‖upperCoefficient r n‖ *
      Real.sin (-(upperCoefficient r n).arg) := by
  calc
    _ = -4 * π * n.factorial * (upperCoefficient r n).im := residual_eq_im r hr n
    _ = _ := by rw [← Complex.norm_mul_sin_arg, Real.sin_neg]; ring

end

end KnuthGould.Contour
