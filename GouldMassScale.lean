module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Second-order logarithmic scaling for the angular bound. A radius shift
of 1/r² lets one sum Cauchy's coefficient bounds without changing the limit. -/

@[expose] public section

namespace KnuthGould.MassScale
open Real Filter
open scoped Topology
noncomputable section

def outer (r : ℝ) := r + r⁻¹^2
def displacement (d r : ℝ) := r⁻¹^2 - d^2 / (2 * outer r)

private theorem invLim : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero

theorem outer_top : Tendsto outer atTop atTop := by
  apply tendsto_atTop_mono (fun r => show r ≤ outer r by unfold outer; nlinarith [sq_nonneg r⁻¹])
    tendsto_id

private theorem ratio : Tendsto (fun r => r / outer r) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add (invLim.pow 3)
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) from (by simpa using h.inv₀ (by norm_num))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [outer]
  field_simp <;> ring

private theorem movement (d : ℝ) :
    Tendsto (fun r => r * displacement d r) atTop (𝓝 (-(d^2/2))) := by
  have hh := invLim.sub ((tendsto_const_nhds (x := d^2/2)).mul ratio)
  apply (show Tendsto _ _ (𝓝 (-(d^2/2))) by simpa using hh).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [displacement]
  field_simp [hr.ne'] <;> ring

private theorem small (d : ℝ) : Tendsto (displacement d) atTop (𝓝 0) := by
  have hh := (movement d).mul invLim
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  field_simp [hr.ne']

/-- The coefficient 1/2 in the logarithmic penalty survives the radius shift. -/
theorem exponential_penalty {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r => r * (exp (displacement d r) - 1)) atTop (𝓝 (-(d^2/2))) := by
  have hneg : ∀ᶠ r in atTop, displacement d r < 0 := by
    have hm := (movement d).eventually_lt_const (show -(d^2/2) < 0 by nlinarith [sq_pos_of_pos hd])
    filter_upwards [hm, eventually_gt_atTop (0:ℝ)] with r hm hr
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hr.le hn)) hm
  have hsmall : Tendsto (displacement d) atTop (𝓝[<] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨small d, hneg⟩
  have hsl := (Real.hasDerivAt_exp 0).tendsto_slope_zero_left.comp hsmall
  have hsl' : Tendsto (fun r => (displacement d r)⁻¹ * (exp (displacement d r)-1))
      atTop (𝓝 1) := by simpa [Function.comp_def, smul_eq_mul] using hsl
  have hh := (movement d).mul hsl'
  apply (show Tendsto _ _ (𝓝 (-(d^2/2))) by simpa using hh).congr'
  filter_upwards [hneg] with r hr
  field_simp [hr.ne]

/-- A fixed polynomial in the logarithmic upper bound disappears at this scale. -/
theorem negligible :
    Tendsto (fun r : ℝ => r / exp r * (100 * r^4 + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (100:ℝ))).mul
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5)).add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  norm_num at h
  apply h.congr
  intro r
  simp only [Real.exp_neg, pow_one]
  ring

end
end KnuthGould.MassScale
