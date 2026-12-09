module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! An explicit uniform bound for integrating a cubic error against a Gaussian
on a symmetric saddle window. -/

@[expose] public section

namespace KnuthGould.Gaussian

open Real MeasureTheory Set
noncomputable section

private theorem half_moment {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    (∫ u in 0..L, |u|^3 * exp (-a*u^2)) ≤ 1 / (2*a^2) := by
  let P (u : ℝ) := -((1 + a*u^2) * exp (-a*u^2)) / (2*a^2)
  have hd (u : ℝ) : HasDerivAt P (u^3 * exp (-a*u^2)) u := by
    have h := ((hasDerivAt_id u).pow 2).const_mul a
    convert! (((h.const_add 1).mul h.neg.exp).neg.div_const (2*a^2)) using 1 <;>
      first | rfl | (ext v; simp [P]) | (simp [neg_mul]; field_simp [ha.ne']; ring)
  have hInt : Continuous (fun u : ℝ => u^3 * exp (-a*u^2)) := by fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hInt.intervalIntegrable (μ := volume) 0 L)
  have hp : 0 ≤ (1 + a*L^2) * exp (-a*L^2) := by positivity
  have hEq : (∫ u in 0..L, |u|^3 * exp (-a*u^2)) = ∫ u in 0..L, u^3 * exp (-a*u^2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL] at hu
    simp only [abs_of_nonneg hu.1]
  rw [hEq, e]
  calc
    _ = 1/(2*a^2) - ((1 + a*L^2) * exp (-a*L^2))/(2*a^2) := by simp [P]; ring
    _ ≤ _ := sub_le_self _ (div_nonneg hp (by positivity))

/-- The total integral of the cubic Gaussian majorant on every symmetric finite
window is at most its full-line moment, `a⁻²`. -/
theorem cubic_moment {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    (∫ u in -L..L, |u|^3 * exp (-a*u^2)) ≤ 1/a^2 := by
  let w := fun u : ℝ => |u|^3 * exp (-a*u^2)
  have hc : Continuous w := by dsimp [w]; fun_prop
  have even : (∫ u in -L..0, w u) = ∫ u in 0..L, w u := by
    have e := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := L) w
    simpa [w] using e.symm
  change (∫ u in -L..L, w u) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
      (hc.intervalIntegrable 0 L), even]
  have hh : (∫ u in 0..L, w u) ≤ 1 / (2*a^2) := half_moment ha hL
  calc
    _ ≤ 1/(2*a^2) + 1/(2*a^2) := add_le_add hh hh
    _ = _ := by field_simp [ha.ne']; ring

/-- A pointwise cubic Gaussian error on the saddle window gives a quantitative
bound for the difference of the complex integrals. -/
theorem integral_error {a L M : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L)
    (herr : ∀ u ∈ Icc (-L) L, ‖f u - g u‖ ≤ M * (|u|^3 * exp (-a*u^2))) :
    ‖(∫ u in -L..L, f u) - ∫ u in -L..L, g u‖ ≤ M/a^2 := by
  have hc : Continuous (fun u : ℝ => M * (|u|^3 * exp (-a*u^2))) := by fun_prop
  rw [← intervalIntegral.integral_sub hf hg]
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : -L ≤ L)
    (Filter.Eventually.of_forall (fun u hu => herr u ⟨hu.1.le, hu.2⟩)) (hc.intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa using cubic_moment ha hL) hM

/-- On the scale `a = c n r` and `M = C n r²`, the integrated error is at
most `C/(c² n)`, uniformly in the window radius. -/
theorem saddle_window_error {c C n r L : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hn : 0 < n) (hr : 0 < r) (hL : 0 ≤ L) {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-L) L) (hg : IntervalIntegrable g volume (-L) L)
    (herr : ∀ u ∈ Icc (-L) L, ‖f u - g u‖ ≤
       (C*n*r^2) * (|u|^3 * exp (-(c*n*r)*u^2))) :
    ‖(∫ u in -L..L, f u) - ∫ u in -L..L, g u‖ ≤ C / (c^2*n) := by
  convert integral_error (show 0 < c*n*r by positivity) hL (show 0 ≤ C*n*r^2 by positivity)
    hf hg herr using 1
  field_simp [hc.ne', hn.ne', hr.ne']

private theorem vanishing_derivative_bound {f g : ℝ → ℂ} {b M : ℝ} (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hzero : f 0 = 0) (hd : ∀ u, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ Icc (-b) b, ‖g u‖ ≤ M) :
    ∀ u ∈ Icc (-b) b, ‖f u‖ ≤ M*b := by
  intro u hu
  have hz : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, hb⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hg (convex_Icc _ _) hz hu
  rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hM)

/-- A bound on the third derivative gives a cubic Taylor remainder at a point
where the value and first two derivatives vanish. -/
theorem cubic_taylor_bound {f f₁ f₂ f₃ : ℝ → ℂ} {M L : ℝ}
    (hM : 0 ≤ M) (h₀ : f 0 = 0) (h₁ : f₁ 0 = 0) (h₂ : f₂ 0 = 0)
    (d₀ : ∀ u, HasDerivAt f (f₁ u) u) (d₁ : ∀ u, HasDerivAt f₁ (f₂ u) u)
    (d₂ : ∀ u, HasDerivAt f₂ (f₃ u) u) (h₃ : ∀ u ∈ Icc (-L) L, ‖f₃ u‖ ≤ M)
    {u : ℝ} (hu : u ∈ Icc (-L) L) : ‖f u‖ ≤ M*|u|^3 := by
  have hb := abs_nonneg u
  have hbL : |u| ≤ L := abs_le.mpr hu
  have hsub : Icc (-|u|) |u| ⊆ Icc (-L) L :=
    Icc_subset_Icc (neg_le_neg hbL) hbL
  have hA := vanishing_derivative_bound hb hM h₂ d₂ (fun v hv => h₃ v (hsub hv))
  have hB := vanishing_derivative_bound hb (mul_nonneg hM hb) h₁ d₁ hA
  have hC := vanishing_derivative_bound hb (mul_nonneg (mul_nonneg hM hb) hb) h₀ d₀ hB
  exact (hC u (abs_le.mp (le_refl |u|))).trans_eq (by ring)

/-- A cubic remainder in the exponent of the Gaussian gives a finite-window
error estimate. The condition of size at most one holds on the usual shrinking
saddle window once its cubic Taylor bound tends to zero. -/
theorem exponential_window_error {c C n r L : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hn : 0 < n) (hr : 0 < r) (hL : 0 ≤ L) {q e : ℝ → ℂ}
    (hq : Continuous q) (he : Continuous e)
    (hquad : ∀ u ∈ Icc (-L) L, (q u).re ≤ -(c*n*r)*u^2)
    (hsmall : ∀ u ∈ Icc (-L) L, ‖e u‖ ≤ 1)
    (hcubic : ∀ u ∈ Icc (-L) L, ‖e u‖ ≤ (C*n*r^2)*|u|^3) :
    ‖(∫ u in -L..L, Complex.exp (q u + e u)) - ∫ u in -L..L, Complex.exp (q u)‖ ≤
      2*C/(c^2*n) := by
  apply saddle_window_error hc (show 0 ≤ 2*C by positivity) hn hr hL
    ((hq.add he).cexp.intervalIntegrable _ _) (hq.cexp.intervalIntegrable _ _)
  intro u hu
  rw [Pi.add_apply, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp]
  calc
    _ ≤ exp (-(c*n*r)*u^2) * (2 * ‖e u‖) :=
      mul_le_mul (Real.exp_le_exp.mpr (hquad u hu))
        (Complex.norm_exp_sub_one_le (hsmall u hu)) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ exp (-(c*n*r)*u^2) * (2 * ((C*n*r^2)*|u|^3)) := by
      gcongr
      exact hcubic u hu
    _ = _ := by ring

/-- Converting the absolute error to units of the local Gaussian scale gives
the explicit factor `sqrt (r/n)`. -/
theorem relative_scale {D E n r : ℝ} (hn : 0 < n) (hr : 0 < r) (hE : E ≤ D/n) :
    E / (1 / √(n*r)) ≤ D * √(r/n) := by
  rw [div_div_eq_mul_div, div_one]
  calc
    _ ≤ (D/n) * √(n*r) := mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hn.le, Real.sqrt_div hr.le]
      have hs := Real.sq_sqrt hn.le
      have hs0 := (Real.sqrt_pos.2 hn).ne'
      field_simp [hn.ne', hs0]
      linear_combination D * hs

end
end KnuthGould.Gaussian
