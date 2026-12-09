module

public import KnuthGould.MassScale
public import KnuthGould.SignedMass

/-! A second-order limit from explicit upper and lower bounds on a circular generating function. -/

@[expose] public section
namespace KnuthGould.MassRate
open SignedMass Real Filter
noncomputable section

/-- The explicit Cauchy upper bound at a larger radius. -/
def CircleUpper (H : ℝ → ℝ) : Prop :=
  ∀ {r R η : ℝ}, 0 ≤ r → r < R → 0 ≤ η → η ≤ Real.pi / 2 →
    H r ≤ (1+R+Real.pi + (R+Real.pi) *
      exp (max (exp (R - (2*Real.pi-η)^2/(2*R))) (exp R * cos η))) * (1-r/R)⁻¹

/-- The scaled logarithm of a signed mass relative to the Bell EGF. -/
def logRelative (H : ℝ → ℝ) (r : ℝ) :=
  r / exp r * (log (H r) - (exp r - 1))

theorem real_radius {r : ℝ} (hr : 2*Real.pi < r) :
    ∃ x : ℝ, 0 < x ∧ ‖lifted x‖ = r ∧ x^2 = r^2-(2*Real.pi)^2 := by
  have hrp : 0 < r := lt_trans (by positivity) hr
  have hsq : 0 < r^2-(2*Real.pi)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r+2*Real.pi by positivity)]
  refine ⟨Real.sqrt (r^2-(2*Real.pi)^2), Real.sqrt_pos.2 hsq, ?_, Real.sq_sqrt hsq.le⟩
  have h := lifted_sq (Real.sqrt (r^2-(2*Real.pi)^2))
  rw [Real.sq_sqrt hsq.le] at h
  nlinarith [norm_nonneg (lifted (Real.sqrt (r^2-(2*Real.pi)^2)))]

/-- Upper comparison after Cauchy summation on a circle larger by 1/r². -/
private theorem log_upper {H : ℝ → ℝ} (hpos : ∀ r, 2*Real.pi < r → 0 < H r)
    (hupper : CircleUpper H) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ Real.pi/2) :
    ∀ᶠ r : ℝ in Filter.atTop, logRelative H r ≤
      r * (exp (MassScale.displacement (2*Real.pi-η) r) - 1) +
      r / exp r * (100*r^4+1) := by
  let d := 2*Real.pi-η
  have hcos : cos η < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (show (0:ℝ) ≤ 0 by rfl) hη' hη
  have hi := tendsto_inv_atTop_zero.comp MassScale.outer_top
  have he : Filter.Tendsto (fun r => exp (-(d^2/2) * (MassScale.outer r)⁻¹))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := -(d^2/2))).mul hi)
  filter_upwards [he.eventually_const_lt hcos, Filter.eventually_gt_atTop (2*Real.pi+2)] with r hcut hr
  have hr1 : 1 ≤ r := by linarith [Real.pi_pos]
  have hrpos : 0 < r := by linarith
  let R := MassScale.outer r
  have hR : r < R := lt_add_of_pos_right _ (pow_pos (inv_pos.mpr hrpos) 2)
  have hRp := hrpos.trans hR
  have hRle : R ≤ r+1 := by
    have hh := (inv_le_one₀ hrpos).2 hr1
    dsimp [R,MassScale.outer]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+r⁻¹ by positivity)]
  let E := exp (R - d^2/(2*R))
  have hE : exp R * cos η ≤ E := by
    have hh := mul_le_mul_of_nonneg_left hcut.le (Real.exp_pos R).le
    dsimp [E]
    convert hh using 1
    rw [← Real.exp_add]
    congr 1
    ring
  have hmass := hupper hrpos.le hR hη.le hη'
  change H r ≤ (1+R+Real.pi+(R+Real.pi)*exp (max E (exp R*cos η)))*(1-r/R)⁻¹ at hmass
  rw [max_eq_left hE] at hmass
  have hgeom : (1-r/R)⁻¹ = 1+r^3 := by
    dsimp [R,MassScale.outer]
    field_simp [hrpos.ne']; ring
  rw [hgeom] at hmass
  have hpoly : 0 < (1+2*R+2*Real.pi)*(1+r^3) := by positivity
  have hrH : 0 < H r := hpos r (by linarith)
  have hbound : H r ≤ ((1+2*R+2*Real.pi)*(1+r^3))*exp E := by
    have hh : 1 ≤ exp E := Real.one_le_exp (exp_pos _).le
    calc
      _ ≤ _ := hmass
      _ ≤ _ := by
        have h' := mul_nonneg (show 0 ≤ 1+R+Real.pi by positivity) (sub_nonneg.mpr hh)
        nlinarith [mul_nonneg (show 0 ≤ 1+r^3 by positivity) h']
  have hlog := Real.log_le_log hrH hbound
  rw [Real.log_mul hpoly.ne' (exp_pos _).ne', Real.log_exp] at hlog
  have hpolyle : (1+2*R+2*Real.pi)*(1+r^3) ≤ 100*r^4 := by
    have h1 : 1+2*R+2*Real.pi ≤ 6*r := by linarith
    have h2 : 1+r^3 ≤ 2*r^3 := by linarith [one_le_pow₀ (n := 3) hr1]
    nlinarith [mul_le_mul h1 h2 (by positivity : 0 ≤ 1+r^3) (by positivity : 0 ≤ 6*r),
      pow_nonneg hrpos.le 4]
  have hlog' : log (H r) ≤ E+100*r^4 := by linarith [Real.log_le_sub_one_of_pos hpoly]
  have hfactor : E = exp r * exp (MassScale.displacement d r) := by
    dsimp [E,MassScale.displacement,R,MassScale.outer]
    rw [← Real.exp_add]; congr 1; ring
  rw [hfactor] at hlog'
  dsimp [logRelative]
  field_simp [Real.exp_ne_zero]
  nlinarith [mul_le_mul_of_nonneg_left hlog' hrpos.le]

/-- The sharp second-order exponential rate holds for both signed masses. -/
theorem sharp_rate {H : ℝ → ℝ} (hpos : ∀ r, 2*Real.pi < r → 0 < H r)
    (hupper : CircleUpper H)
    (hlower : ∀ {x : ℝ}, 0 < x → -(2 * Real.pi^2) - (2 * Real.pi^4)/x^2 ≤
      logRelative H ‖lifted x‖) :
    Filter.Tendsto (logRelative H) Filter.atTop (nhds (-(2*Real.pi^2))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let c := (2*Real.pi^2)^2
    have hmul : Filter.Tendsto (fun r : ℝ => c * (r⁻¹)^2) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
    have hδ := hmul.eventually_lt_const (show 0 < -(2*Real.pi^2)-b by linarith)
    filter_upwards [hδ, Filter.eventually_gt_atTop (4*Real.pi+1)] with r hr hr'
    obtain ⟨x,hx,hxr,hx2⟩ := real_radius (show 2*Real.pi < r by linarith [Real.pi_pos])
    have hlow := hlower hx
    rw [hxr] at hlow
    change b < logRelative H r
    apply lt_of_lt_of_le _ hlow
    have hrp : 0 < r := by linarith [Real.pi_pos]
    have hh : r^2 ≤ 2*x^2 := by
      nlinarith [mul_nonneg (show 0 ≤ r-4*Real.pi by linarith)
        (show 0 ≤ r+4*Real.pi by positivity), Real.pi_pos]
    have hcompare : 2*Real.pi^4/x^2 ≤ c * (r⁻¹)^2 := by
      dsimp [c]
      field_simp [hrp.ne', hx.ne']
      nlinarith [mul_nonneg (pow_nonneg Real.pi_pos.le 4) (sub_nonneg.mpr hh)]
    linarith
  · intro b hb
    let η := min (Real.pi/4) ((b+2*Real.pi^2)/(4*Real.pi))
    have hp := Real.pi_pos
    have hη : 0 < η := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    have hη' : η ≤ Real.pi/2 := (min_le_left _ _).trans (by linarith)
    have hdist : -( (2*Real.pi-η)^2/2) < b := by
      have hh := (le_div_iff₀ (show 0 < 4*Real.pi by positivity)).mp
        (show η ≤ (b+2*Real.pi^2)/(4*Real.pi) from min_le_right _ _)
      nlinarith [sq_nonneg η]
    have hlim := (MassScale.exponential_penalty (d := 2*Real.pi-η)
      (by linarith)).add MassScale.negligible
    have he := hlim.eventually_lt_const (show -((2*Real.pi-η)^2/2)+0 < b by linarith)
    filter_upwards [log_upper hpos hupper hη hη', he] with r hr hr'
    exact hr.trans_lt hr'

end
end KnuthGould.MassRate
