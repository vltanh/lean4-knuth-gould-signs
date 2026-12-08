import GouldRelocation
import GouldGaussianTail
import GouldRunTransfer

/-! Identification of the Gaussian obtained from the centered upper contour with
the nonzero complex model used by the integer sign-transfer theorem. -/

namespace KnuthGould.ModelIdentity
open Filter Complex Saddle Relocation ArcIntegral GaussianTail
open scoped Topology
noncomputable section

theorem upperAt_mul_exp : ∀ᶠ x : ℝ in atTop, upperAt x * Complex.exp (upperAt x) = x := by
  filter_upwards [saddleAt_equations,eventually_gt_atTop (0:ℝ)] with x hx hp
  have h := congrArg Complex.exp hx.1
  rw [Complex.exp_add,Complex.exp_log (upperAt_ne_zero x),Complex.exp_add,
    ← Complex.ofReal_exp,Real.exp_log hp] at h
  push_cast at h
  simpa [Complex.exp_two_pi_mul_I,mul_comm] using h

private theorem orbit_action {s : ℂ} {x : ℝ} (hs : s ≠ 0)
    (he : s * Complex.exp s = x) :
    ((‖s‖ ^ (-x) : ℝ) : ℂ) * osc x s.arg * Complex.exp (Complex.exp s) =
      Complex.exp ((x:ℂ)*action s) := by
  have hr := norm_pos_iff.mpr hs
  have hlog : Complex.log s = ((Real.log ‖s‖ : ℝ):ℂ) + (s.arg:ℂ)*I := by
    simpa only [Complex.log_re,Complex.log_im] using (Complex.re_add_im (Complex.log s)).symm
  have hval : Complex.exp s = (x:ℂ)*s⁻¹ := by
    rw [←he]; field_simp [hs]
  rw [Real.rpow_def_of_pos hr,Complex.ofReal_exp,osc,←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [hval,action,hlog]
  push_cast
  ring

private theorem prefactor_center {s : ℂ} {x : ℝ} (hs : s ≠ 0)
    (he : s * Complex.exp s = x) :
    prefactor s x * center s = ((2*Real.pi:ℝ):ℂ)⁻¹ * Complex.exp ((x:ℂ)*action s) := by
  rw [← orbit_action hs he]
  unfold prefactor center
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    _ = (((2*(Real.pi:ℂ))⁻¹) * (((‖s‖^(-x):ℝ):ℂ) * osc x s.arg *
        Complex.exp (Complex.exp s))) * (-I * I) := by field_simp [hp]; ring
    _ = _ := by rw [neg_mul,Complex.I_mul_I,neg_neg,mul_one]

private theorem real_amplitude {x u E : ℝ} (hx : 0<x) (hu : 0<u) :
    E*Real.sqrt ((2*Real.pi)/(x*u))/(2*Real.pi) = E / Real.sqrt (2*Real.pi*x*u) := by
  have hp : 0<2*Real.pi := by positivity
  have h₀ : 0 < 2*Real.pi*x*u := by positivity
  have h₁ : Real.sqrt ((2*Real.pi)/(x*u)) * Real.sqrt (2*Real.pi*x*u) = 2*Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2*Real.pi/(x*u)*(2*Real.pi*x*u) = (2*Real.pi)^2 by field_simp; ring]
    exact Real.sqrt_sq hp.le
  field_simp [hp.ne',(Real.sqrt_pos.2 h₀).ne']
  linear_combination E*h₁

/-- The radius, rotation, sheet jump and complex square-root phase combine to
the same unwrapped Gaussian model as the one used for the residual signs. -/
theorem gaussian_factor_eq_term : ∀ᶠ x : ℝ in atTop,
    prefactor (upperAt x) x * center (upperAt x) * factor (upperAt x) x = gaussianTerm x := by
  filter_upwards [upperAt_mul_exp,eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x he hx hv
  let s := upperAt x
  let w := (x:ℂ)*action s
  have hu := zero_lt_one.trans_le (parameter_spec hv).1
  have hr : 0 < s.re := abscissa_pos hu
  have hs : 0 < 1+s.re := by linarith
  have hn : 0 < ‖1+s‖ := norm_pos_iff.mpr (by
    intro hh; have hh' := congrArg Complex.re hh; simp at hh'; linarith)
  have hθ : w.im - (1+s).arg/2 = -(gaussianPhase x) := by
    simp [w,s,gaussianPhase,Complex.mul_im]; ring
  have hmag : Real.exp w.re * ‖factor s x‖ / (2*Real.pi) = gaussianMagnitude x := by
    rw [factor_norm s hx]
    simpa [w,s,gaussianMagnitude,Complex.mul_re] using
      real_amplitude (E := Real.exp w.re) hx hn
  change prefactor s x * center s * factor s x = _
  rw [prefactor_center (upperAt_ne_zero x) he,mul_assoc,action_polar w s hx hs,hθ]
  unfold gaussianTerm
  rw [←hmag]
  push_cast
  ring

end
end KnuthGould.ModelIdentity
