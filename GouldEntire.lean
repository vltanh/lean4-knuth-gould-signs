import GouldFlow
import GouldIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RealDeriv

/-! The residual sequence as the Taylor coefficients of an entire function.
Printed row `n + 2` has left entry `rho (n + 2)`. The values of the
sequence at 0 and 1 use the scalar convention of Knuth's exercise. -/

namespace KnuthGould.Contour

open Complex Real Set
open scoped ComplexConjugate

noncomputable section

def rho : ℕ → ℝ
  | 0 => -Integral.delta
  | 1 => 1 - Integral.delta
  | n + 2 => residual Integral.delta n 0

def kernel (z : ℂ) : ℂ := Complex.exp (1 - Complex.exp z)

theorem kernel_real (x : ℝ) : kernel x = (Integral.kernel x : ℂ) := by
  simp [kernel, Integral.kernel, Complex.ofReal_exp]

theorem kernel_derivative (z : ℂ) : HasDerivAt kernel (-Complex.exp z * kernel z) z := by
  convert (((Complex.hasDerivAt_exp z).const_sub (1 : ℂ)).cexp) using 1 <;>
    first | rfl | (simp [kernel]; ring)

private theorem primitive_exists : ∃ h : ℂ → ℂ, h 0 = 0 ∧ ∀ z, HasDerivAt h (kernel z) z := by
  have hd : Differentiable ℂ kernel := fun z => (kernel_derivative z).differentiableAt
  obtain ⟨h,h0,h'⟩ := hd.isExactOn_univ.with_val_at 0 0
  exact ⟨h, h0, fun z => h' z (Set.mem_univ _)⟩

/-- The normalized entire primitive of the integrating factor. -/
def primitive : ℂ → ℂ := primitive_exists.choose

theorem primitive_zero : primitive 0 = 0 := primitive_exists.choose_spec.1
theorem primitive_derivative (z : ℂ) : HasDerivAt primitive (kernel z) z :=
  primitive_exists.choose_spec.2 z

theorem primitive_real (x : ℝ) : primitive x = (Integral.primitive x : ℂ) := by
  let g : ℝ → ℂ := fun y => primitive y - Integral.primitive y
  have hd (y : ℝ) : HasDerivAt g 0 y := by
    simpa only [g, Pi.sub_def, kernel_real, sub_self] using!
      ((primitive_derivative (y : ℂ)).comp_ofReal.sub (Integral.primitive_deriv y).ofReal_comp)
  have h := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  simpa [g, primitive_zero, Integral.primitive, sub_eq_zero] using h

/-- The entire solution of `F' = 1 + exp(z) F` with `F(0) = -δ`. -/
def egf (z : ℂ) : ℂ := (primitive z - Integral.delta) / kernel z

theorem egf_derivative (z : ℂ) : HasDerivAt egf (1 + Complex.exp z * egf z) z := by
  have hk : kernel z ≠ 0 := Complex.exp_ne_zero _
  have hd := ((primitive_derivative z).sub_const (Integral.delta : ℂ)).div (kernel_derivative z) hk
  convert hd using 1 <;> first | rfl | (simp only [egf]; field_simp [hk]; ring)

theorem egf_entire : Differentiable ℂ egf := fun z => (egf_derivative z).differentiableAt
theorem egf_real (x : ℝ) : egf x = (Integral.solution x : ℂ) := by
  simp [egf, Integral.solution, primitive_real, kernel_real]

private theorem derivative_tower (n : ℕ) (x : ℝ) :
    iteratedDeriv n egf (x : ℂ) = (Flow.tower Integral.solution n x : ℂ) := by
  induction n generalizing x with
  | zero => simpa [Flow.tower] using egf_real x
  | succ n ih =>
    have hd := egf_entire.contDiff.differentiable_iteratedDeriv' n (x : ℂ)
    have hf := hd.hasDerivAt.comp_ofReal
    rw [show (fun t : ℝ => iteratedDeriv n egf (t : ℂ)) =
       (fun t : ℝ => (Flow.tower Integral.solution n t : ℂ)) from funext ih] at hf
    rw [iteratedDeriv_succ]
    exact hf.unique (Flow.tower_derivative Integral.solution_deriv n x).ofReal_comp

/-- The Taylor jet is the actual first-column residual at all integer orders. -/
theorem derivative_zero (n : ℕ) : iteratedDeriv n egf 0 = (rho n : ℂ) := by
  have h := derivative_tower n 0
  rw [Complex.ofReal_zero] at h
  rw [h]
  congr 1
  match n with
  | 0 => exact Integral.solution_zero
  | 1 => simp [Flow.tower, Flow.slope, rho, Integral.solution_zero, sub_eq_add_neg]
  | n+2 =>
    simpa [Flow.tower, rho] using Flow.jet_at_zero Integral.solution_zero n (n+1) (le_refl _)

/-- The exponential generating series of the residuals converges everywhere. -/
theorem residual_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (rho n : ℂ) * z^n / n.factorial) (egf z) := by
  have h := Complex.hasSum_taylorSeries_of_entire egf_entire 0 z
  simp only [sub_zero, smul_eq_mul, derivative_zero] at h
  convert h using 1
  funext n
  ring

/-- Cauchy's exact coefficient integral at an arbitrary positive radius. -/
theorem cauchy_residual (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∮ z in C(0, r), (1 / z^(n+1)) * egf z) =
       (2 * (Real.pi : ℂ) * I / n.factorial) * rho n := by
  simpa only [sub_zero, smul_eq_mul, derivative_zero] using
    (egf_entire.differentiableOn (s := Metric.closedBall (0 : ℂ) r)).circleIntegral_one_div_sub_center_pow_smul hr n

/-- The coefficient-first form used for radius and growth estimates. -/
theorem residual_series (z : ℂ) :
    HasSum (fun n : ℕ => (rho n : ℂ) / n.factorial * z^n) (egf z) := by
  convert residual_hasSum z using 1
  funext n
  ring

theorem egf_conj (z : ℂ) : egf (conj z) = conj (egf z) := by
  rw [← (residual_hasSum (conj z)).tsum_eq, ← (residual_hasSum z).tsum_eq, Complex.conj_tsum]
  simp

end

end KnuthGould.Contour
