module

public import KnuthGould.Contour
public import KnuthGould.ArcIntegral

/-! Center the Cauchy semicircle at its complex saddle. The common radius and
phase factor cancels in the relative coefficient error. -/

@[expose] public section

namespace KnuthGould.Relocation
open Real Complex Contour ArcIntegral LocalModel
noncomputable section

def prefactor (s : ℂ) (x : ℝ) : ℂ :=
  (((‖s‖ ^ (-x) / (4 * Real.pi^2) : ℝ) : ℂ) * (-I)) * osc x s.arg

def raw (s : ℂ) (x : ℝ) : ℂ :=
  ∫ u in -s.arg..Real.pi-s.arg, actual egf s x u

private theorem original_shift (s : ℂ) (x u : ℝ) :
    egf (circleMap 0 ‖s‖ (u+s.arg)) * Complex.exp (-(x*(u+s.arg):ℝ)*I) =
      osc x s.arg * actual egf s x u := by
  rw [orbit_shift]
  unfold osc actual
  have hh : Complex.exp (-(x*(u+s.arg):ℝ)*I) =
      Complex.exp (-(I*(x:ℂ))*(s.arg:ℂ)) * Complex.exp (-(I*(x:ℂ))*(u:ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hh]
  unfold osc
  ring

theorem coefficient_eq (s : ℂ) (x : ℝ) :
    upperCoefficient ‖s‖ x = prefactor s x * raw s x := by
  let f := fun t : ℝ => egf (circleMap 0 ‖s‖ t) * Complex.exp (-(x*t:ℝ)*I)
  have ht : (∫ t in 0..Real.pi, f t) = ∫ u in -s.arg..Real.pi-s.arg, f (u+s.arg) := by
    rw [intervalIntegral.integral_comp_add_right]
    simp
  unfold upperCoefficient prefactor raw
  change _ * (∫ t in 0..Real.pi, f t) = _
  rw [ht]
  simp only [f, original_shift, intervalIntegral.integral_const_mul]
  ring

theorem relative_error {s : ℂ} (hs : s ≠ 0) (x : ℝ) {Q : ℂ} (hQ : Q ≠ 0) :
    ‖upperCoefficient ‖s‖ x / (prefactor s x * center s * Q) - 1‖ =
      ‖raw s x - center s*Q‖ / (‖center s‖*‖Q‖) := by
  have hr := norm_pos_iff.mpr hs
  have hpre : prefactor s x ≠ 0 := by
    unfold prefactor osc
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (neg_ne_zero.mpr I_ne_zero))
      (Complex.exp_ne_zero _)
  have hc : center s ≠ 0 := by unfold center; exact mul_ne_zero (by simp [Real.pi_ne_zero]) (Complex.exp_ne_zero _)
  rw [coefficient_eq,← norm_mul,← norm_div]
  congr 1
  field_simp

end
end KnuthGould.Relocation
