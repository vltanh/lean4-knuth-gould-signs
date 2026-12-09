module

public import KnuthGould.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The classical Euler–Gompertz integral

The substitution `v = exp(t) - 1` identifies the bounded-solution parameter
with the limit of the usual truncated Euler–Gompertz integrals. -/

@[expose] public section

namespace KnuthGould.Integral

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def truncatedGompertz (y : ℝ) : ℝ := ∫ v in (0 : ℝ)..y, exp (-v) / (1 + v)

/-- Equality of truncated integrals after an explicit change of variables. -/
theorem primitive_eq_truncated (x : ℝ) : primitive x = truncatedGompertz (exp x - 1) := by
  let f := fun t : ℝ => exp t - 1
  let g := fun v : ℝ => exp (-v) / (1 + v)
  have hg : ContinuousOn g (f '' uIcc 0 x) := by
    apply (Real.continuous_exp.comp continuous_neg).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
    rintro _ ⟨t, _, rfl⟩
    dsimp [f]
    linarith [exp_pos t]
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := x) (f := f)
    (f' := Real.exp) (g := g) (fun t _ => (Real.hasDerivAt_exp t).sub_const 1)
    Real.continuous_exp.continuousOn hg
  have hin : (fun z => (g ∘ f) z * exp z) = kernel := by
    funext z
    change exp (-(exp z - 1)) / (1 + (exp z - 1)) * exp z = exp (1 - exp z)
    rw [show -(exp z - 1) = 1 - exp z by ring, show 1 + (exp z - 1) = exp z by ring,
      div_mul_cancel₀ _ (exp_pos z).ne']
  rw [hin, show f 0 = 0 by simp [f]] at h
  exact h

/-- The real number `delta` is the classical improper Euler–Gompertz integral. -/
theorem tends_classical_integral : Tendsto truncatedGompertz atTop (𝓝 delta) := by
  have ha : Tendsto (fun y : ℝ => y + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have ht := tends_integral.comp (Real.tendsto_log_atTop.comp ha)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  change primitive (log (y + 1)) = truncatedGompertz y
  rw [primitive_eq_truncated, Real.exp_log (by linarith : 0 < y + 1), add_sub_cancel_right]

end
end KnuthGould.Integral
