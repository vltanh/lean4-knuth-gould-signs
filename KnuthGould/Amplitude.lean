module

public import KnuthGould.SignedMass
public import KnuthGould.MassRate
public import KnuthGould.Entire
public import KnuthGould.Localization
public import Mathlib.Analysis.Complex.Liouville

/-! Quantitative growth of the positive and negative subsequences of the
first-column Gould residual at the Euler–Gompertz constant. -/

@[expose] public section

namespace KnuthGould.Amplitude
open Contour SignedMass Real Filter
noncomputable section

theorem series : Represents rho egf := by
  intro z
  simpa [coeff] using residual_series z

theorem one_period_im (x : ℝ) :
    (egf (lifted x)).im = 2 * Real.pi * Real.exp (Real.exp x) := by
  have h := Localization.periodJump egf egf_derivative (x : ℂ) 1
  simp only [Int.cast_one, one_mul] at h
  change (egf ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)).im = _
  push_cast
  rw [h, egf_real, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp [Complex.mul_im, Complex.mul_re]
  rw [← Complex.ofReal_exp x, Complex.exp_ofReal_re]

/-- Each sign of the actual scalar residual has a double-exponential
weighted mass at every radius reached by the shifted real axis. -/
theorem signed_mass_lower {s : ℝ} (hs : |s| = 1) (x : ℝ) :
    Real.exp (Real.exp x) ≤ mass rho s ‖lifted x‖ := by
  apply mass_lower series _ one_period_im hs
  intro r hr
  simpa [egf_real] using Integral.solution_bounded r hr

theorem signed_bell_mass_lower {s x : ℝ} (hs : |s| = 1) (hx : 0 < x) :
    let r := ‖lifted x‖;
    -(2 * Real.pi^2) - (2 * Real.pi^4)/x^2 ≤
      r / Real.exp r * (Real.log (mass rho s r) - (Real.exp r - 1)) :=
  bell_mass_lower hx (signed_mass_lower hs x)

/-- For every k ≥ 1 and every exponential factor, arbitrarily late terms
of either sign exceed that factor times the k-th root of (n!)^(k−1). -/
theorem signed_excursions {s : ℝ} (hs : |s| = 1)
    (k : ℕ) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K) (N : ℕ) :
    ∃ n ≥ N, K^n * (n.factorial : ℝ)^k <
      (max (s * rho n) 0)^k * n.factorial := by
  obtain ⟨n, hn, he⟩ := excursions series hs (signed_mass_lower hs) k hk K hK N
  refine ⟨n, hn, ?_⟩
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hmax : max (s * coeff rho n) 0 = max (s * rho n) 0 / n.factorial := by
    simpa [coeff, mul_div_assoc] using (max_div_div_right hf.le (s*rho n) 0)
  rw [hmax, div_pow] at he
  have h := mul_lt_mul_of_pos_right he (pow_pos hf k)
  convert h using 1
  field_simp

/-- An explicit upper bound on each of the two signed masses from a
larger circle. The two exponential terms correspond to the two regions
on either side of the height 2π − η. -/
theorem signed_mass_upper {s r R η : ℝ} (hs : |s| = 1)
    (hr : 0 ≤ r) (hR : r < R) (hη₀ : 0 ≤ η) (hη : η ≤ Real.pi / 2) :
    mass rho s r ≤ (1+R+Real.pi + (R+Real.pi) *
      Real.exp (max (Real.exp (R - (2*Real.pi-η)^2/(2*R))) (Real.exp R * Real.cos η))) *
      (1-r/R)⁻¹ := by
  let C := 1+R+Real.pi + (R+Real.pi) *
    Real.exp (max (Real.exp (R - (2*Real.pi-η)^2/(2*R))) (Real.exp R * Real.cos η))
  have hRp : 0 < R := hr.trans_lt hR
  have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) R) : ‖egf z‖ ≤ C := by
    apply Localization.circle_bound egf_derivative _ z hRp _ hη₀ hη
    · intro x hx
      simpa [egf_real, Real.norm_eq_abs] using Integral.solution_bounded x hx
    · simpa [Metric.mem_sphere, dist_zero_right] using (Metric.mem_sphere.mp hz).le
  have hpow (n : ℕ) : |coeff rho n| ≤ C / R^n := by
    have hn := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hRp
      egf_entire.diffContOnCl hcircle
    rw [derivative_zero] at hn
    have hf : 0 < (n.factorial : ℝ) := by positivity
    rw [coeff, abs_div, abs_of_pos hf, div_le_iff₀ hf]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc,
      Complex.norm_real, Real.norm_eq_abs] using hn
  have hrt : 0 ≤ r/R := div_nonneg hr hRp.le
  have hlt : r/R < 1 := (div_lt_one hRp).2 hR
  have hsum := (hasSum_geometric_of_lt_one hrt hlt).mul_left C
  change (∑' n : ℕ, _) ≤ C * _
  rw [← hsum.tsum_eq]
  apply (summable_mass series hs hr).tsum_le_tsum _ hsum.summable
  intro n
  have hpos : max (s * coeff rho n) 0 ≤ |coeff rho n| :=
    max_le (by simpa [abs_mul, hs] using le_abs_self (s * coeff rho n)) (abs_nonneg _)
  calc
    _ ≤ (C/R^n) * r^n := mul_le_mul_of_nonneg_right (hpos.trans (hpow n)) (pow_nonneg hr n)
    _ = _ := by rw [div_pow]; ring

/-- The normalized logarithm of the weighted mass of each sign tends to −2π². -/
theorem signed_mass_rate {s : ℝ} (hs : |s| = 1) :
    Tendsto (MassRate.logRelative (mass rho s)) atTop (nhds (-(2*Real.pi^2))) := by
  apply MassRate.sharp_rate _ (fun hr hR hη₀ hη => signed_mass_upper hs hr hR hη₀ hη)
    (fun hx => signed_bell_mass_lower hs hx)
  intro r hr
  obtain ⟨x, hx, hxr, -⟩ := MassRate.real_radius hr
  rw [← hxr]
  exact (Real.exp_pos _).trans_le (signed_mass_lower hs x)

end
end KnuthGould.Amplitude
