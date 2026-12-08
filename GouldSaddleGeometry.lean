module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Set Real
open scoped Topology

namespace KnuthGould.Saddle
noncomputable section

/-! For the first upper saddle write `s = a + i b` and `u = a / b`.
Its argument is arctan(1/u) and b plus that argument is one full turn.
All index-space assertions below concern sufficiently large positive x. -/

def angle (u : ℝ) := arctan u⁻¹
def height (u : ℝ) := 2 * π - angle u
def abscissa (u : ℝ) := u * height u
def radialExcess (u : ℝ) := log (1 + (u⁻¹)^2) / 2
def logIndex (u : ℝ) := abscissa u + log (abscissa u) + radialExcess u
def saddle (u : ℝ) : ℂ := ⟨abscissa u, height u⟩

theorem height_pos (u : ℝ) : 0 < height u := by
  dsimp [height, angle]; linarith [arctan_lt_pi_div_two u⁻¹, pi_pos]

theorem abscissa_pos {u : ℝ} (hu : 0 < u) : 0 < abscissa u :=
  mul_pos hu (height_pos u)

private theorem excess_nonneg (u : ℝ) : 0 ≤ radialExcess u := by
  exact div_nonneg (log_nonneg (by nlinarith [sq_nonneg u⁻¹])) (by norm_num)

theorem saddle_arg {u : ℝ} (hu : 0 < u) : (saddle u).arg = angle u := by
  have ha : 0 < (saddle u).re := abscissa_pos hu
  have h₁ : -(π/2) < (saddle u).arg := by
    exact (Complex.neg_pi_div_two_lt_arg_iff).2 (Or.inl ha)
  have h₂ : (saddle u).arg < π / 2 := by
    exact (Complex.arg_lt_pi_div_two_iff).2 (Or.inl ha)
  rw [← arctan_tan h₁ h₂, Complex.tan_arg]
  change arctan (height u / (u * height u)) = arctan u⁻¹
  congr 1
  field_simp [hu.ne', (height_pos u).ne']

theorem saddle_log_norm {u : ℝ} (hu : 0 < u) :
    log ‖saddle u‖ = log (abscissa u) + radialExcess u := by
  have ha := abscissa_pos hu
  have hb := height_pos u
  have hn : (saddle u).normSq = (abscissa u)^2 * (1 + (u⁻¹)^2) := by
    rw [Complex.normSq_apply]
    change abscissa u * abscissa u + height u * height u = _
    unfold abscissa
    field_simp [hu.ne']
  rw [Complex.norm_def, hn, Real.log_sqrt (by positivity : 0 ≤ (abscissa u)^2 * _),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  unfold radialExcess
  ring

/-- The exact log equation specifies the first nonreal branch, including its winding. -/
theorem saddle_equation {u : ℝ} (hu : 0 < u) :
    saddle u + Complex.log (saddle u) = (logIndex u : ℂ) + (2 * π : ℝ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.log_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, saddle_log_norm hu]
    change abscissa u + (log (abscissa u) + radialExcess u) = logIndex u
    unfold logIndex; ring
  · simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      saddle_arg hu]
    change 2 * π - angle u + angle u = 2*π
    ring

theorem gap_exists {u : ℝ} (hu : 0 < u) :
    ∃ d ∈ Icc (0:ℝ) (radialExcess u),
      d + log (1 + d / abscissa u) = radialExcess u := by
  let f : ℝ → ℝ := fun d => d + log (1 + d / abscissa u)
  have ha := abscissa_pos hu
  have h := excess_nonneg u
  have hc : ContinuousOn f (Icc 0 (radialExcess u)) := by
    apply continuousOn_id.add
    apply ContinuousOn.log
    · exact continuousOn_const.add (continuousOn_id.div_const _)
    · intro d hd
      exact ne_of_gt (by nlinarith [div_nonneg hd.1 ha.le] : 0 < 1 + d / abscissa u)
  apply intermediate_value_Icc h hc
  constructor
  · simpa [f] using h
  · dsimp [f]; linarith [log_nonneg (show 1 ≤ 1 + radialExcess u / abscissa u by
      linarith [div_nonneg h ha.le])]

/-- Offset of the positive saddle from the real part of the upper saddle. -/
def gap (u : ℝ) : ℝ := if hu : 0 < u then (gap_exists hu).choose else 0
def principal (u : ℝ) := abscissa u + gap u

private theorem gap_spec {u : ℝ} (hu : 0 < u) :
    gap u ∈ Icc 0 (radialExcess u) ∧
    gap u + log (1 + gap u / abscissa u) = radialExcess u := by
  simpa [gap, hu] using (gap_exists hu).choose_spec

theorem principal_equation {u : ℝ} (hu : 0 < u) :
    principal u + log (principal u) = logIndex u := by
  have ha := abscissa_pos hu
  obtain ⟨⟨hd,_⟩,he⟩ := gap_spec hu
  have harg : 0 < 1 + gap u / abscissa u := by linarith [div_nonneg hd ha.le]
  have eq : principal u = abscissa u * (1 + gap u / abscissa u) := by
    unfold principal; field_simp
  rw [show log (principal u) = log (abscissa u) + log (1 + gap u / abscissa u) by
    rw [eq, log_mul ha.ne' harg.ne']]
  dsimp [principal, logIndex]
  linarith

private theorem angle_zero : Tendsto angle atTop (𝓝 0) := by
  change Tendsto (fun u : ℝ => arctan u⁻¹) _ _
  simpa [Function.comp_def] using
    (continuous_arctan.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))

theorem height_limit : Tendsto height atTop (𝓝 (2*π)) := by
  change Tendsto (fun u => 2*π-angle u) _ _
  simpa using (tendsto_const_nhds (x := 2*π)).sub angle_zero

theorem abscissa_top : Tendsto abscissa atTop atTop :=
  tendsto_id.atTop_mul_pos (by positivity : 0 < 2*π) height_limit

theorem inv_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero

private theorem excess_zero : Tendsto radialExcess atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).add (inv_zero.pow 2)).log (by norm_num)
  change Tendsto (fun u : ℝ => log (1+(u⁻¹)^2)/2) _ _
  simpa using hh.div_const 2

private theorem gap_zero : Tendsto gap atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds excess_zero
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using (gap_spec hu).1.1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using (gap_spec hu).1.2

private theorem scaled_excess : Tendsto (fun u => abscissa u ^ 2 * radialExcess u)
    atTop (𝓝 ((2*π)^2/2)) := by
  have invsq : Tendsto (fun u : ℝ => (u⁻¹)^2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using inv_zero.pow 2, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using sq_pos_of_pos (inv_pos.mpr hu)
  have h := (hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto_slope_zero_right.comp invsq
  have hr : Tendsto (fun u : ℝ => u^2 * log (1+(u⁻¹)^2)) atTop (𝓝 1) := by
    simpa [Function.comp_def, smul_eq_mul] using h
  convert ((height_limit.pow 2).mul hr).div_const 2 using 1
  · ext u; unfold abscissa radialExcess; ring
  · simp

/-- The real-part displacement has its sharp second-order constant. -/
theorem scaled_gap : Tendsto (fun u => abscissa u ^ 2 * gap u)
    atTop (𝓝 ((2*π)^2/2)) := by
  have lo := scaled_excess.div ((tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_inv_atTop_zero.comp abscissa_top)) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lo) scaled_excess
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have ha := abscissa_pos hu
    obtain ⟨⟨hd,_⟩,he⟩ := gap_spec hu
    apply (div_le_iff₀ (by positivity : 0 < 1+(abscissa u)⁻¹)).2
    have hb := log_le_sub_one_of_pos (by linarith [div_nonneg hd ha.le] :
      0 < 1 + gap u / abscissa u)
    have h : radialExcess u ≤ gap u * (1 + (abscissa u)⁻¹) := by
      rw [←he]; simpa [mul_add, div_eq_mul_inv] using (add_le_add_left (by linarith :
        log (1 + gap u / abscissa u) ≤ gap u / abscissa u) (gap u))
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg (abscissa u))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    exact mul_le_mul_of_nonneg_left (gap_spec hu).1.2 (sq_nonneg _)

theorem logIndex_ratio : Tendsto (fun u => logIndex u / abscissa u) atTop (𝓝 1) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp abscissa_top
  have hinv := tendsto_inv_atTop_zero.comp abscissa_top
  have hex := excess_zero.mul hinv
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).add hlog).add hex
  simp only [add_zero, mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  dsimp [logIndex, Function.comp_def]
  field_simp [(abscissa_pos hu).ne']

/-- The saddle action divided by x. Multiplication by x recovers x/s − x log s. -/
def action (s : ℂ) : ℂ := s⁻¹ - Complex.log s

private theorem scaled_inverse_gap : Tendsto
    (fun u => abscissa u^2 * ((saddle u)⁻¹.re - (principal u)⁻¹)) atTop (𝓝 0) := by
  have hp := (tendsto_const_nhds (x := (1:ℝ))).add (inv_zero.pow 2)
  have hd := (tendsto_const_nhds (x := (1:ℝ))).add
    (gap_zero.mul (tendsto_inv_atTop_zero.comp abscissa_top))
  have hl := ((height_limit.mul inv_zero).neg.div hp (by norm_num)).add
    (gap_zero.div hd (by norm_num))
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_div, neg_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hb := height_pos u
  have hg := (gap_spec hu).1.1
  have hw : 0 < u * height u + gap u := by positivity
  rw [Complex.inv_re, Complex.normSq_apply]
  dsimp [Function.comp_def, saddle, abscissa, principal]
  field_simp [hu.ne', hb.ne', hw.ne']; ring

/-- The sharp exponential penalty for the first nonreal saddle relative to the positive one. -/
theorem action_penalty : Tendsto (fun u => logIndex u^2 *
    ((action (saddle u)).re - (action (principal u : ℂ)).re)) atTop (𝓝 (-2*π^2)) := by
  have hh := (logIndex_ratio.pow 2).mul (scaled_inverse_gap.sub scaled_gap)
  rw [show (1:ℝ)^2 * (0-(2*π)^2/2) = -2*π^2 by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have ha := abscissa_pos hu
  have hw : 0 < principal u := add_pos_of_pos_of_nonneg ha (gap_spec hu).1.1
  have he := principal_equation hu
  have hn := saddle_log_norm hu
  have hdiff : log ‖saddle u‖ - log (principal u) = gap u := by
    change abscissa u + gap u + log (principal u) = abscissa u + log (abscissa u) + radialExcess u at he
    linarith
  simp only [action, Complex.sub_re, Complex.log_re, ← Complex.ofReal_inv,
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  rw [show (saddle u)⁻¹.re - log ‖saddle u‖ - ((principal u)⁻¹ - log (principal u)) =
    ((saddle u)⁻¹.re - (principal u)⁻¹) - gap u by linarith]
  field_simp [ha.ne']

theorem scaled_angle : Tendsto (fun u => abscissa u * angle u) atTop (𝓝 (2*π)) := by
  have h := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hh : Tendsto (fun u : ℝ => u * angle u) atTop (𝓝 1) := by
    simpa [angle, Function.comp_def, smul_eq_mul] using h
  convert height_limit.mul hh using 1
  · ext u; unfold abscissa; ring
  · simp

/-- The sign convention makes the magnitude of the first upper saddle phase positive. -/
theorem action_phase : Tendsto (fun u => logIndex u * -(action (saddle u)).im)
    atTop (𝓝 (2*π)) := by
  have hi := inv_zero.div ((tendsto_const_nhds (x := (1:ℝ))).add (inv_zero.pow 2))
    (by norm_num)
  have hh := logIndex_ratio.mul (scaled_angle.add hi)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hb := height_pos u
  simp only [action, Complex.sub_im, Complex.inv_im, Complex.log_im, saddle_arg hu,
    Complex.normSq_apply]
  dsimp [saddle, abscissa]
  field_simp [hu.ne', hb.ne']; ring

private theorem logIndex_top : Tendsto logIndex atTop atTop := by
  apply tendsto_atTop_mono' atTop _ abscissa_top
  filter_upwards [abscissa_top.eventually_ge_atTop 1] with u hu
  dsimp [logIndex]
  linarith [Real.log_nonneg hu, excess_nonneg u]

private theorem logIndex_continuous (R : ℝ) : ContinuousOn logIndex (Icc 1 R) := by
  intro u hu
  have h : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have ha := abscissa_pos h
  have hb : 0 < 1+(u⁻¹)^2 := by positivity
  have hc : ContinuousAt abscissa u := by
    unfold abscissa height angle; fun_prop (disch := positivity)
  refine ContinuousAt.continuousWithinAt ?_
  apply (hc.add (hc.log ha.ne')).add
  unfold radialExcess
  fun_prop (disch := positivity)

theorem parameter_exists {ell : ℝ} (hl : logIndex 1 ≤ ell) :
    ∃ u, 1 ≤ u ∧ logIndex u = ell := by
  obtain ⟨R, hR, hbound⟩ := ((eventually_ge_atTop (1:ℝ)).and (logIndex_top.eventually_ge_atTop ell)).exists
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc hR (logIndex_continuous R) ⟨hl,hbound⟩
  exact ⟨u,hu.1,h⟩

/-- A parameter corresponding to each sufficiently large log-index. -/
def parameter (ell : ℝ) : ℝ := if h : logIndex 1 ≤ ell then (parameter_exists h).choose else 1

theorem parameter_spec {ell : ℝ} (h : logIndex 1 ≤ ell) :
    1 ≤ parameter ell ∧ logIndex (parameter ell) = ell := by
  simpa [parameter,h] using (parameter_exists h).choose_spec

theorem parameter_top : Tendsto parameter atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (logIndex_continuous B)
  filter_upwards [eventually_ge_atTop (logIndex 1), eventually_gt_atTop M] with ell he hm
  obtain ⟨hl,hr⟩ := parameter_spec he
  by_contra! hn
  have hb := hM (mem_image_of_mem logIndex (show parameter ell ∈ Icc 1 B from ⟨hl,hn.le⟩))
  linarith

def upperAt (x : ℝ) := saddle (parameter (log x))
def principalAt (x : ℝ) := principal (parameter (log x))

/-- Every sufficiently large x has this first upper saddle and positive real saddle. -/
theorem saddleAt_equations : ∀ᶠ x : ℝ in atTop,
    upperAt x + Complex.log (upperAt x) = (log x : ℂ) + (2*π : ℝ)*Complex.I ∧
    0 < principalAt x ∧ principalAt x + log (principalAt x) = log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x hx
  obtain ⟨hu,he⟩ := parameter_spec hx
  have h := lt_of_lt_of_le zero_lt_one hu
  exact ⟨(saddle_equation h).trans (by rw [he]),
    add_pos_of_pos_of_nonneg (abscissa_pos h) (gap_spec h).1.1,
    (principal_equation h).trans he⟩

theorem principalAt_top : Tendsto principalAt atTop atTop := by
  have hp : Tendsto principal atTop atTop := by
    apply tendsto_atTop_mono' atTop _ abscissa_top
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    exact le_add_of_nonneg_right (gap_spec hu).1.1
  exact hp.comp (parameter_top.comp Real.tendsto_log_atTop)

theorem principalAt_mul_exp : ∀ᶠ x : ℝ in atTop, principalAt x * exp (principalAt x) = x := by
  filter_upwards [saddleAt_equations,eventually_gt_atTop (0:ℝ)] with x hs hx
  obtain ⟨_,hw,he⟩ := hs
  have h := congrArg exp he
  simpa [Real.exp_add,Real.exp_log hw,Real.exp_log hx,mul_comm] using h

theorem log_div_principalAt : Tendsto (fun x => log x / principalAt x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp principalAt_top)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [saddleAt_equations] with x hs
  obtain ⟨_,hw,he⟩ := hs
  dsimp [Function.comp_def]
  rw [←he,add_div,div_self hw.ne']

/-- Sharp action penalty as the index itself tends to infinity. -/
theorem index_action_penalty : Tendsto (fun x => (log x)^2 *
    ((action (upperAt x)).re - (action (principalAt x : ℂ)).re))
    atTop (𝓝 (-2*π^2)) := by
  apply (action_penalty.comp (parameter_top.comp Real.tendsto_log_atTop)).congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x hx
  dsimp [upperAt, principalAt, Function.comp_def]
  rw [(parameter_spec hx).2]

/-- Leading phase of the first upper saddle as the index tends to infinity. -/
theorem index_action_phase : Tendsto (fun x => log x * -(action (upperAt x)).im)
    atTop (𝓝 (2*π)) := by
  apply (action_phase.comp (parameter_top.comp Real.tendsto_log_atTop)).congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x hx
  dsimp [upperAt, Function.comp_def]
  rw [(parameter_spec hx).2]

/-- Unwrapped phase of the leading upper-saddle term, including the Gaussian factor. -/
def gaussianPhase (x : ℝ) := x * -(action (upperAt x)).im + (1 + upperAt x).arg / 2

theorem gaussianPhase_limit : Tendsto (fun x => log x / x * gaussianPhase x)
    atTop (𝓝 (2*π)) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he : Tendsto (fun x => (log x / x) * ((1 + upperAt x).arg / 2)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using h.mul_const (-π / 2)) (by simpa using h.mul_const (π / 2))
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have hx' := zero_lt_one.trans hx
      exact mul_le_mul_of_nonneg_left (by linarith [Complex.neg_pi_lt_arg (1 + upperAt x)])
        (div_nonneg (log_nonneg hx.le) hx'.le)
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have hx' := zero_lt_one.trans hx
      exact mul_le_mul_of_nonneg_left (by linarith [Complex.arg_le_pi (1 + upperAt x)])
        (div_nonneg (log_nonneg hx.le) hx'.le)
  have hsum := index_action_phase.add he
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold gaussianPhase
  field_simp [hx.ne']

/-- The ratio of the two Gaussian denominators, before the square root, tends to one. -/
theorem gaussian_norm_ratio : Tendsto
    (fun u => ‖1 + saddle u‖ / (1 + principal u)) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp abscissa_top
  have hA := (tendsto_const_nhds (x := (1:ℝ))).add hi
  have hN := ((hA.pow 2).add (inv_zero.pow 2)).sqrt
  have hD := (tendsto_const_nhds (x := (1:ℝ))).add
    (((tendsto_const_nhds (x := (1:ℝ))).add gap_zero).mul hi)
  have hr := hN.div hD (by norm_num)
  norm_num at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have ha := abscissa_pos hu
  have hb := height_pos u
  have hg := (gap_spec hu).1.1
  have he : (1 + saddle u).normSq =
      (abscissa u)^2 * ((1 + (abscissa u)⁻¹)^2 + (u⁻¹)^2) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_im,Complex.add_re,Complex.one_re,Complex.one_im,zero_add]
    dsimp [saddle,abscissa]
    field_simp [hu.ne',hb.ne']; ring
  rw [Complex.norm_def, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  dsimp [Function.comp_def, principal]
  have h : 0 < 1 + (abscissa u + gap u) := by positivity
  field_simp [ha.ne',h.ne']; ring

/-- Log ratio of the leading upper and principal Gaussian saddle magnitudes. -/
def gaussianLogRatio (x : ℝ) := x *((action (upperAt x)).re - (action (principalAt x : ℂ)).re)
  - log (‖1+upperAt x‖/(1+principalAt x)) / 2

theorem gaussianLogRatio_limit : Tendsto (fun x => (log x)^2 / x * gaussianLogRatio x)
    atTop (𝓝 (-2*π^2)) := by
  have h : Tendsto (fun x : ℝ => (log x)^2 / x) atTop (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
  have hlog := (gaussian_norm_ratio.log one_ne_zero).comp
    (parameter_top.comp Real.tendsto_log_atTop)
  have he := h.mul (hlog.div_const 2)
  have hh := index_action_penalty.sub he
  simp only [log_one, zero_div, mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp [gaussianLogRatio,upperAt,principalAt,Function.comp_def]
  field_simp [hx.ne']

/-- On an integer interval an uncertain crossing zone of width less than one allows
one switch from positive to negative after deleting zeros. The witness is the first
negative index; all earlier entries are nonnegative and all later ones nonpositive. -/
theorem single_crossing_window (f : ℕ → ℝ) {l r : ℕ} {t e : ℝ}
    (hwidth : 2*e < 1) (hlr : l ≤ r) (hl : 0 < f l) (hr : f r < 0)
    (hleft : ∀ i ∈ Icc l r, (i:ℝ) < t-e → 0 < f i)
    (hright : ∀ i ∈ Icc l r, t+e < (i:ℝ) → f i < 0) :
    ∃ k ∈ Ioc l r, f k < 0 ∧
      (∀ i ∈ Ico l k, 0 ≤ f i) ∧ (∀ i ∈ Icc k r, f i ≤ 0) := by
  classical
  have hex : ∃ k, l ≤ k ∧ f k < 0 := ⟨r,hlr,hr⟩
  let k := Nat.find hex
  obtain ⟨hlk, hk⟩ := Nat.find_spec hex
  change l ≤ k at hlk
  change f k < 0 at hk
  have hkr : k ≤ r := Nat.find_min' hex ⟨hlr,hr⟩
  have hne : l ≠ k := by intro he; rw [←he] at hk; linarith
  refine ⟨k,⟨lt_of_le_of_ne hlk hne,hkr⟩,hk,?_,?_⟩
  · intro i hi
    by_contra! hneg
    exact Nat.find_min hex hi.2 ⟨hi.1,hneg⟩
  · intro i hi
    by_contra! hpos
    have hki : k < i := lt_of_le_of_ne hi.1 (by intro he; subst i; linarith)
    have hgap : (k:ℝ) + 1 ≤ i := by exact_mod_cast hki
    have hkbound : t-e ≤ (k:ℝ) := by
      by_contra! h; linarith [hleft k ⟨hlk,hkr⟩ h]
    have hibound : (i:ℝ) ≤ t+e := by
      by_contra! h; linarith [hright i ⟨hlk.trans hi.1,hi.2⟩ h]
    linarith

end
end KnuthGould.Saddle
