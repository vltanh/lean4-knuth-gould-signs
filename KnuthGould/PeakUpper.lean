module

public import KnuthGould.Amplitude
public import KnuthGould.BellReference
public import KnuthGould.PointMass
public import KnuthGould.SaddleGeometry

/-! Upper half of the sharp signed peak theorem for the actual first-column
residual, including the original Bell denominator. -/

@[expose] public section

namespace KnuthGould.PeakUpper
open Real Filter Contour SignedMass
open scoped Topology
noncomputable section

private theorem negligible :
    Tendsto (fun r : ℝ => r / exp r * (5*r+3)) atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x := (5:ℝ))).mul
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)).add
    ((tendsto_const_nhds (x := (3:ℝ))).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1))
  norm_num at hh
  apply hh.congr
  intro r
  simp only [Real.exp_neg]
  ring

private theorem term_bound {s r : ℝ} (hs : |s|=1) (hr : 1 ≤ r) (n : ℕ)
    (hn : (n:ℝ) = r*exp r) (hy : 0 < s*rho n) :
    log (s*rho n/BellReference.scalar n) ≤
      log (mass rho s r) - (exp r-1) + (5*r+3) := by
  have hrp : 0 < r := by linarith
  have hnp : 0 < (n:ℝ) := hn ▸ mul_pos hrp (exp_pos r)
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hB := BellReference.scalar_pos n
  have hb := PointMass.central (B := BellReference.scalar n) hr hn (fun m => by
    rw [BellReference.scalar_moment]; exact PoissonMoment.single_term n m)
  have hh := (summable_mass Amplitude.series hs hrp.le).le_tsum n (fun j _ =>
    mul_nonneg (le_max_right _ _) (pow_nonneg hrp.le j))
  have hypos : 0 ≤ s*coeff rho n := by rw [coeff,←mul_div_assoc]; positivity
  rw [max_eq_left hypos,coeff,←mul_div_assoc] at hh
  have hyl := Real.log_le_log (show 0 < s*rho n / n.factorial*r^n by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hy.ne' hf.ne'] at hyl
  rw [Real.log_div (by positivity) hf.ne', Real.log_mul hB.ne' (by positivity)] at hb
  change log (s*rho n) - log (n.factorial : ℝ) + log (r^n) ≤ log (mass rho s r) at hyl
  have hnlog : log (n:ℝ) ≤ 2*r := by
    rw [hn,Real.log_mul hrp.ne' (exp_pos _).ne',Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos hrp]
  rw [Real.log_div hy.ne' hB.ne']
  linarith

/-- Eventually every residual of the specified sign is below any logarithmic
rate strictly above −2π². -/
theorem eventually_below {s : ℝ} (hs : |s|=1) {b : ℝ} (hb : -(2*Real.pi^2) < b) :
    ∀ᶠ n : ℕ in atTop, 0 < s*rho n →
      (log (n:ℝ))^2 / n * log (s*rho n/BellReference.scalar n) < b := by
  have hR := Saddle.principalAt_top.comp tendsto_natCast_atTop_atTop
  have hq := (Saddle.log_div_principalAt.comp tendsto_natCast_atTop_atTop).pow 2
  have hlim := hq.mul (((Amplitude.signed_mass_rate hs).add negligible).comp hR)
  have hlim' := hlim.eventually_lt_const
    (show (1:ℝ)^2 * (-(2*Real.pi^2) + 0) < b by simpa using hb)
  have hrel := tendsto_natCast_atTop_atTop.eventually Saddle.principalAt_mul_exp
  filter_upwards [hR.eventually_ge_atTop 1, hrel, hlim'] with n hr hn hnext
  let r := Saddle.principalAt n
  change 1 ≤ r at hr
  change r * exp r = (n:ℝ) at hn
  have hrp : 0 < r := by linarith
  intro hy
  have hh := term_bound hs hr n hn.symm hy
  have hsc : (log (n:ℝ))^2/n = (log (n:ℝ)/r)^2 * (r/exp r) := by
    calc
      _ = (log (n:ℝ))^2 / (r*exp r) := by rw [hn]
      _ = _ := by field_simp
  change (log (n:ℝ)/r)^2 *
    (MassRate.logRelative (mass rho s) r + r/exp r*(5*r+3)) < b at hnext
  rw [hsc]
  apply lt_of_le_of_lt _ hnext
  unfold MassRate.logRelative
  have hnon : 0 ≤ (log (n:ℝ)/r)^2*(r/exp r) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hh hnon]

end
end KnuthGould.PeakUpper
