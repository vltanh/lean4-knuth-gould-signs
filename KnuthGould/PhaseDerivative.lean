module

public import KnuthGould.SaddleGeometry
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Filter Set Real
open scoped Topology
noncomputable section
namespace KnuthGould.Saddle

/-- Derivative of the imaginary height with respect to the real branch parameter. -/
def heightSlope (u : ℝ) := (1+u^2)⁻¹

/-- Imaginary part of minus the reciprocal saddle. -/
def inversePhase (u : ℝ) := heightSlope u / height u

/-- Derivative of the log-index in the parameter. -/
def indexSlope (u : ℝ) := height u + 2*u*heightSlope u + inversePhase u

private theorem angle_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt angle (-heightSlope u) u := by
  have h := (hasDerivAt_arctan u⁻¹).comp u ((hasDerivAt_id u).inv hu.ne')
  convert h using 1 <;> try rfl
  unfold heightSlope
  simp only [id_eq]
  field_simp [hu.ne']; ring

private theorem height_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt height (heightSlope u) u := by
  change HasDerivAt (fun u => 2*π-angle u) _ _
  simpa using (angle_deriv hu).const_sub (2*π)

private theorem slope_deriv (u : ℝ) :
    HasDerivAt heightSlope (-2*u*(heightSlope u)^2) u := by
  have hp : (1+u^2) ≠ 0 := by positivity
  have h := (((hasDerivAt_id u).pow 2).const_add 1).inv hp
  convert h using 1 <;> try rfl
  unfold heightSlope
  simp only [id_eq,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one]
  field_simp [hp]

private theorem inverse_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt inversePhase (-(inversePhase u)^2 - 2*u*inversePhase u*heightSlope u) u := by
  have hb := height_pos u
  convert (slope_deriv u).div (height_deriv hu) hb.ne' using 1 <;> try rfl
  unfold inversePhase
  field_simp [hb.ne']; ring

private theorem abscissa_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt abscissa (height u + u*heightSlope u) u := by
  change HasDerivAt (id * height) _ _
  simpa using (hasDerivAt_id u).mul (height_deriv hu)

private theorem index_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt logIndex (indexSlope u) u := by
  have ha := abscissa_pos hu
  have hb := height_pos u
  have h₁ := (abscissa_deriv hu).add ((abscissa_deriv hu).log ha.ne')
  have h₂ := (((((hasDerivAt_id u).inv hu.ne').pow 2).const_add 1).log
    (by positivity : (1+(u⁻¹)^2) ≠ 0)).div_const 2
  convert h₁.add h₂ using 1 <;> try rfl
  unfold indexSlope inversePhase heightSlope abscissa
  simp only [Pi.pow_apply,Pi.inv_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  field_simp [hu.ne',hb.ne']; ring

private theorem indexSlope_pos {u : ℝ} (hu : 0 < u) : 0 < indexSlope u := by
  have hb := height_pos u
  unfold indexSlope inversePhase heightSlope
  positivity

private theorem index_strict : StrictMonoOn logIndex (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro u hu
    exact (index_deriv hu).continuousAt.continuousWithinAt
  · intro u hu
    have h : 0 < u := interior_subset hu
    rw [(index_deriv h).deriv]
    exact indexSlope_pos h

private theorem parameter_continuous {v : ℝ} (hv : logIndex 1 < v) :
    ContinuousAt parameter v := by
  obtain ⟨hU,he⟩ := parameter_spec hv.le
  have hu : 0 < parameter v := lt_of_lt_of_le zero_lt_one hU
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb₁,hb₂⟩ := exists_between (max_lt ha hu)
    have hbpos : 0 < b := (le_max_right a 0).trans_lt hb₁
    have hlt : logIndex b < v := he ▸ index_strict hbpos hu hb₂
    filter_upwards [lt_mem_nhds hlt,lt_mem_nhds hv] with y hy hyv
    obtain ⟨hY,heY⟩ := parameter_spec hyv.le
    have hypos := zero_lt_one.trans_le hY
    have hbY : b < parameter y := (index_strict.lt_iff_lt hbpos hypos).mp (by rw [heY]; exact hy)
    exact (le_max_left a 0).trans_lt (hb₁.trans hbY)
  · intro b hb
    have hbpos := hu.trans hb
    have hlt : v < logIndex b := he ▸ index_strict hu hbpos hb
    filter_upwards [gt_mem_nhds hlt,lt_mem_nhds hv] with y hy hyv
    obtain ⟨hY,heY⟩ := parameter_spec hyv.le
    exact (index_strict.lt_iff_lt (zero_lt_one.trans_le hY) hbpos).mp (by rw [heY]; exact hy)

private theorem parameter_deriv {v : ℝ} (hv : logIndex 1 < v) :
    HasDerivAt parameter (indexSlope (parameter v))⁻¹ v := by
  have hu := zero_lt_one.trans_le (parameter_spec hv.le).1
  apply HasDerivAt.of_local_left_inverse (parameter_continuous hv) (index_deriv hu)
    (indexSlope_pos hu).ne'
  filter_upwards [lt_mem_nhds hv] with y hy using (parameter_spec hy.le).2

private theorem inversePhase_eq {u : ℝ} (hu : 0 < u) :
    -(action (saddle u)).im = angle u + inversePhase u := by
  simp only [action,Complex.sub_im,Complex.inv_im,Complex.log_im,saddle_arg hu,Complex.normSq_apply]
  dsimp [saddle,abscissa,inversePhase,heightSlope]
  have hb := height_pos u
  field_simp [hu.ne',hb.ne']; ring

/-- Parameter formula for the small angle of the Gaussian prefactor. -/
def gaussianAngle (u : ℝ) := arctan (height u / (1 + abscissa u))

private theorem gaussianAngle_eq {u : ℝ} (hu : 0 < u) :
    (1 + saddle u).arg = gaussianAngle u := by
  have ha := abscissa_pos hu
  have h : 0 < (1+saddle u).re := by change 0<1+abscissa u; linarith
  rw [← arctan_tan ((Complex.neg_pi_div_two_lt_arg_iff).2 (Or.inl h))
    ((Complex.arg_lt_pi_div_two_iff).2 (Or.inl h)),Complex.tan_arg]
  simp [gaussianAngle,saddle]

def gaussianAngleSlope (u : ℝ) :=
  (heightSlope u - (height u)^2) / ((1+abscissa u)^2 + (height u)^2)

private theorem gaussianAngle_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt gaussianAngle (gaussianAngleSlope u) u := by
  have ha := abscissa_pos hu
  have hb := height_pos u
  have hp : (1+abscissa u) ≠ 0 := by positivity
  have h := (hasDerivAt_arctan _).comp u
    ((height_deriv hu).div ((abscissa_deriv hu).const_add 1) hp)
  convert h using 1 <;> try rfl
  unfold gaussianAngleSlope abscissa
  simp only [Pi.div_apply]
  field_simp [hb.ne',hu.ne']; ring

/-- Exact derivative of the leading Gaussian phase, including its prefactor. -/
theorem gaussianPhase_hasDerivAt {x : ℝ} (hx : 0 < x) (hlarge : logIndex 1 < log x) :
    HasDerivAt gaussianPhase
      (angle (parameter (log x)) + gaussianAngleSlope (parameter (log x)) /
        (2*x*indexSlope (parameter (log x)))) x := by
  let u := parameter (log x)
  have hu : 0 < u := zero_lt_one.trans_le (parameter_spec hlarge.le).1
  have hb := height_pos u
  have hd := indexSlope_pos hu
  have hU := (parameter_deriv hlarge).comp x (hasDerivAt_log hx.ne')
  have hA := ((angle_deriv hu).add (inverse_deriv hu)).comp x hU
  have hB := ((gaussianAngle_deriv hu).comp x hU).div_const 2
  have h := ((hasDerivAt_id x).mul hA).add hB
  have cancel : -heightSlope u + (-(inversePhase u)^2 - 2*u*inversePhase u*heightSlope u) =
      -inversePhase u * indexSlope u := by
    unfold inversePhase indexSlope
    unfold inversePhase
    field_simp [hb.ne']; ring
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, Pi.add_apply, id_eq, one_mul, cancel]
    change angle u + inversePhase u + x * ((-inversePhase u * indexSlope u) *
      ((indexSlope u)⁻¹ * x⁻¹)) + gaussianAngleSlope u * ((indexSlope u)⁻¹*x⁻¹)/2 =
      angle u + gaussianAngleSlope u/(2*x*indexSlope u)
    field_simp [hx.ne',hd.ne']
    ring
  · filter_upwards [(continuousAt_log hx.ne').eventually (lt_mem_nhds hlarge)] with y hy
    have hp := zero_lt_one.trans_le (parameter_spec hy.le).1
    simp [gaussianPhase,upperAt,inversePhase_eq hp,gaussianAngle_eq hp,Function.comp_def]


private theorem parameter_angle_limit : Tendsto (fun u => logIndex u * angle u)
    atTop (𝓝 (2*π)) := by
  have h := logIndex_ratio.mul scaled_angle
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  field_simp [(abscissa_pos hu).ne']

private theorem gaussianCorrection_limit :
    Tendsto (fun u => gaussianAngleSlope u / (2*indexSlope u)) atTop (𝓝 0) := by
  have hD : Tendsto heightSlope atTop (𝓝 0) := by
    have hh : Tendsto (fun u : ℝ => 1+u^2) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ tendsto_id
      filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
      dsimp; nlinarith [sq_nonneg (u-1)]
    exact tendsto_inv_atTop_zero.comp hh
  have htop : Tendsto (fun u => ((1+abscissa u)^2 + (height u)^2) * (2*indexSlope u))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ abscissa_top
    filter_upwards [eventually_gt_atTop (0:ℝ),height_limit.eventually
      (lt_mem_nhds (show 1<2*π by linarith [one_le_pi_div_two]))] with u hu hb
    have ha := abscissa_pos hu
    have hb' := height_pos u
    have hi : 1 ≤ indexSlope u := by
      unfold indexSlope inversePhase heightSlope
      linarith [show 0≤2*u*(1+u^2)⁻¹ by positivity,
        show 0≤(1+u^2)⁻¹/height u by positivity]
    calc
      _ ≤ (1+abscissa u)^2 + (height u)^2 := by nlinarith [sq_nonneg (abscissa u),sq_nonneg (height u)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have h := (hD.sub (height_limit.pow 2)).div_atTop htop
  apply h.congr'
  filter_upwards with u
  simp only [gaussianAngleSlope,div_div]

/-- The spacings of the leading zero crossings are governed by this exact slope limit. -/
theorem gaussianPhase_deriv_limit : Tendsto (fun x => log x * deriv gaussianPhase x)
    atTop (𝓝 (2*π)) := by
  have hu := parameter_top.comp Real.tendsto_log_atTop
  have ha := parameter_angle_limit.comp hu
  have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.mul
    (gaussianCorrection_limit.comp hu)
  have h := ha.add hsmall
  simp only [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (logIndex 1),
    eventually_gt_atTop (0:ℝ)] with x hlog hx
  rw [(gaussianPhase_hasDerivAt hx hlog).deriv]
  dsimp [Function.comp_def]
  rw [(parameter_spec hlog.le).2]
  have hd := indexSlope_pos (zero_lt_one.trans_le (parameter_spec hlog.le).1)
  field_simp [hx.ne',hd.ne']


end KnuthGould.Saddle
end
