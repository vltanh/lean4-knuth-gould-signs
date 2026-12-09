module

public import KnuthGould.LocalModel
public import KnuthGould.SaddleGeometry

/-! An admissible window for the actual first upper saddle as its index grows. -/

@[expose] public section
namespace KnuthGould.SaddleWindow
open Real Filter Saddle
open scoped Topology
noncomputable section

def radius (x : ℝ) := ‖upperAt x‖
def width (x : ℝ) := radius x / √x

private theorem pars : Tendsto (fun x => parameter (log x)) atTop atTop :=
  parameter_top.comp Real.tendsto_log_atTop

theorem real_top : Tendsto (fun x => (upperAt x).re) atTop atTop := abscissa_top.comp pars
theorem height_lim : Tendsto (fun x => (upperAt x).im) atTop (𝓝 (2*π)) := height_limit.comp pars

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun x => Complex.re_le_norm (upperAt x)) real_top

private theorem norm_ratio : Tendsto (fun x => radius x/(upperAt x).re) atTop (𝓝 1) := by
  have hsmall := height_lim.abs.mul (tendsto_inv_atTop_zero.comp real_top)
  have hhi := (tendsto_const_nhds (x := (1:ℝ))).add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using hhi)
  · filter_upwards [real_top.eventually_gt_atTop 0] with x hx
    exact (one_le_div hx).2 (Complex.re_le_norm _)
  · filter_upwards [real_top.eventually_gt_atTop 0] with x hx
    have hh := Complex.norm_le_abs_re_add_abs_im (upperAt x)
    rw [abs_of_pos hx] at hh
    change radius x / (upperAt x).re ≤ 1 + |(upperAt x).im| * (upperAt x).re⁻¹
    rw [← div_eq_mul_inv, ← div_self hx.ne', ← add_div]
    exact div_le_div_of_nonneg_right hh hx.le

theorem radial_log : Tendsto (fun x => radius x / log x) atTop (𝓝 1) := by
  have hratio := logIndex_ratio.comp pars
  have hl : Tendsto (fun x => log x/(upperAt x).re) atTop (𝓝 1) := by
    apply hratio.congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x hx
    dsimp [Function.comp_def, upperAt, saddle]
    rw [(parameter_spec hx).2]
  have hh := norm_ratio.div hl one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [real_top.eventually_gt_atTop 0] with x hx
  change (radius x / (upperAt x).re) / (log x / (upperAt x).re) = radius x / log x
  field_simp [hx.ne']

theorem radius_pow_div_sqrt (k : ℕ) :
    Tendsto (fun x => radius x ^ k / √x) atTop (𝓝 0) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp Real.tendsto_sqrt_atTop
  have hh := ((radial_log.pow k).mul (tendsto_const_nhds (x := (2:ℝ)^k))).mul h
  have h' : Tendsto (fun x : ℝ => (radius x / log x)^k * (2:ℝ)^k * (log (√x)^k / √x))
      atTop (𝓝 0) := by simpa [Function.comp_def] using hh
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl := Real.log_pos hx
  rw [Real.log_sqrt (by linarith),div_pow,div_pow]
  field_simp [hl.ne', pow_ne_zero k hl.ne']

theorem saddle_eq : ∀ᶠ x : ℝ in atTop, upperAt x * Complex.exp (upperAt x) = (x:ℂ) := by
  filter_upwards [saddleAt_equations,real_top.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x h hr hx
  have hne : upperAt x ≠ 0 := by intro hh; simp [hh] at hr
  have hh := congrArg Complex.exp h.1
  rw [Complex.exp_add,Complex.exp_log hne,Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hx] at hh
  push_cast at hh
  have he : Complex.exp ((2:ℂ)*Real.pi*Complex.I) = 1 := Complex.exp_two_pi_mul_I
  rw [he,mul_one] at hh
  exact (mul_comm _ _).trans hh

theorem admissible : ∀ᶠ x : ℝ in atTop,
    1 ≤ radius x ∧ 0 ≤ width x ∧ radius x * width x ≤ 1 ∧
    radius x ≤ 2*(1+(upperAt x).re) ∧ (5*exp 1*x*radius x^2)*width x^3 ≤ 1 := by
  have h₁ := (radius_pow_div_sqrt 2).eventually_lt_const zero_lt_one
  have h₂ := (radius_pow_div_sqrt 5).eventually_lt_const
    (show 0 < 1/(5*exp 1) by positivity)
  have hr := norm_ratio.eventually_lt_const (by norm_num : (1:ℝ)<2)
  filter_upwards [h₁,h₂,hr,real_top.eventually_gt_atTop 0,
    radius_top.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with x h₁ h₂ hr ha hr1 hx
  have hxp := Real.sqrt_pos.2 hx
  have hsq := Real.sq_sqrt hx.le
  have hrad : 0 ≤ radius x := norm_nonneg _
  unfold width
  refine ⟨hr1, div_nonneg hrad hxp.le, ?_, ?_, ?_⟩
  · convert h₁.le using 1; ring
  · linarith [(div_lt_iff₀ ha).mp hr]
  · have hh := (lt_div_iff₀ (by positivity : 0 < 5*exp 1)).mp h₂
    calc
      _ = (radius x^5/√x)*(5*exp 1) := by
        field_simp [hxp.ne']; nlinarith [congrArg (fun z : ℝ => z*radius x^5*exp 1) hsq]
      _ ≤ _ := hh.le

end
end KnuthGould.SaddleWindow
