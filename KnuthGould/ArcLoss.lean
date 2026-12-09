module

public import KnuthGould.WindowAssembly
public import KnuthGould.SaddleGeometry
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Angular loss on the first nonreal saddle arc

The derivative of the real saddle exponent has an exact sine factor. The
slope of its argument controls the loss on both sides of the saddle. -/

@[expose] public section
namespace KnuthGould.ArcLoss
open Real Set
noncomputable section

def g (r θ : ℝ) := exp (r*cos θ)*cos (r*sin θ)
def q (r θ : ℝ) := θ + r*sin θ

/-- Real part of the inner exponential on the Cauchy circle. -/
theorem g_eq (r θ : ℝ) : g r θ = (Complex.exp (circleMap 0 r θ)).re := by
  simp [g,circleMap_zero,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem q_derivative (r θ : ℝ) : HasDerivAt (q r) (1+r*cos θ) θ := by
  simpa [q,Pi.add_def] using! ((hasDerivAt_id θ).add ((Real.hasDerivAt_sin θ).const_mul r))

/-- Exact angular derivative of the real exponent. -/
theorem g_derivative (r θ : ℝ) :
    HasDerivAt (g r) (-r*exp (r*cos θ)*sin (q r θ)) θ := by
  have h₁ := (Real.hasDerivAt_exp _).comp θ ((Real.hasDerivAt_cos θ).const_mul r)
  have h₂ := (Real.hasDerivAt_cos _).comp θ ((Real.hasDerivAt_sin θ).const_mul r)
  convert h₁.mul h₂ using 1
  · rfl
  · simp only [q,Function.comp_apply,Real.sin_add]; ring

/-- The branch used in the residual saddle expansion satisfies the required
real angular stationarity equation. -/
theorem saddle_stationary {u : ℝ} (hu : 0 < u) :
    q ‖Saddle.saddle u‖ (Saddle.angle u) = 2*π := by
  have hh := Complex.norm_mul_sin_arg (Saddle.saddle u)
  rw [Saddle.saddle_arg hu] at hh
  rw [q,hh]
  change Saddle.angle u + (2*π - Saddle.angle u) = _
  ring

theorem saddle_angle_mem {u : ℝ} (hu : 1 ≤ u) : Saddle.angle u ∈ Icc 0 (π/3) := by
  have h₀ : 0 < u := by linarith
  have h₁ : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  exact ⟨Real.arctan_nonneg.mpr (inv_nonneg.mpr h₀.le),
    (Real.arctan_le_arctan_iff.mpr h₁).trans (by rw [Real.arctan_one]; linarith [Real.pi_pos])⟩

private theorem advance {r s t : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (ht : t ∈ Icc 0 (π/3)) (hst : s ≤ t) : r/2*(t-s) ≤ q r t-q r s := by
  apply (convex_Icc (0:ℝ) (π/3)).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (q_derivative r x).continuousAt.continuousWithinAt)
    (fun x _ => (q_derivative r x).differentiableAt.differentiableWithinAt) _ s hs t ht hst
  intro x hx
  have hx' := interior_subset hx
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hx'.1 (by linarith [Real.pi_pos] : π/3 ≤ π) hx'.2
  rw [Real.cos_pi_div_three] at hc
  rw [(q_derivative r x).deriv]
  nlinarith [mul_le_mul_of_nonneg_left hc hr]

private theorem increasing {r s t : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (ht : t ∈ Icc 0 (π/3)) (hst : s ≤ t) : q r s ≤ q r t := by
  have h := advance hr hs ht hst
  linarith [mul_nonneg (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr hst)]

private theorem sin_slope {r s t : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (ht : t ∈ Icc 0 (π/3)) (hst : s ≤ t) (hq : q r t-q r s ≤ π/2) :
    r/π*(t-s) ≤ sin (q r t-q r s) := by
  have h := advance hr hs ht hst
  have h₀ := sub_nonneg.mpr (increasing hr hs ht hst)
  have hh := Real.mul_le_sin h₀ hq
  calc
    _ = (2/π)*(r/2*(t-s)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans hh

/-- Explicit quadratic loss throughout the central half of the first positive lobe.
At a saddle, `q r s = 2π`; the endpoints determine the uniform exponential factor. -/
theorem gaussian_loss {r s θ : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 (π/3))
    (hθ : θ ∈ Icc 0 (π/3)) (hstat : q r s = 2*π) (hband : |q r θ-2*π| ≤ π/2) :
    g r θ + (r/2*exp (r*cos (max s θ))*(r/π))*(θ-s)^2 ≤ g r s := by
  let E := exp (r*cos (max s θ))
  let K := r/2 * E * (r/π)
  let f := fun t => g r t+K*(t-s)^2
  have hD (t : ℝ) : HasDerivAt f (-r*exp (r*cos t)*sin (q r t)+2*K*(t-s)) t := by
    convert (g_derivative r t).add ((((hasDerivAt_id t).sub_const s).pow 2).const_mul K) using 1
    · rfl
    · simp; ring
  have hE (t : ℝ) (ht : 0 ≤ t) (hm : t ≤ max s θ) : E ≤ exp (r*cos t) := by
    have hM : max s θ ≤ π := (max_le hs.2 hθ.2).trans (by linarith [Real.pi_pos])
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi ht hM hm) hr.le)
  by_cases h : s ≤ θ
  · have hm : AntitoneOn f (Icc s θ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hD x).continuousAt.continuousWithinAt)
        (fun x _ => (hD x).differentiableAt.differentiableWithinAt)
      intro t ht
      obtain ⟨hst,htθ⟩ := interior_subset ht
      have ht' : t ∈ Icc 0 (π/3) := ⟨hs.1.trans hst,htθ.trans hθ.2⟩
      have hsin := sin_slope hr.le hs ht' hst (by
        have hh := increasing hr.le ht' hθ htθ
        rw [hstat]; linarith [(abs_le.mp hband).2])
      rw [hstat,Real.sin_sub_two_pi] at hsin
      have hmul := mul_le_mul (hE t ht'.1 (htθ.trans (le_max_right _ _))) hsin
        (mul_nonneg (div_nonneg hr.le Real.pi_pos.le) (sub_nonneg.mpr hst)) (exp_pos _).le
      rw [(hD t).deriv]
      dsimp [K]
      linarith only [mul_le_mul_of_nonneg_left hmul hr.le]
    simpa [f,K,E] using hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have h' := le_of_not_ge h
    have hm : MonotoneOn f (Icc θ s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hD x).continuousAt.continuousWithinAt)
        (fun x _ => (hD x).differentiableAt.differentiableWithinAt)
      intro t ht
      obtain ⟨hθt,hts⟩ := interior_subset ht
      have ht' : t ∈ Icc 0 (π/3) := ⟨hθ.1.trans hθt,hts.trans hs.2⟩
      have hsin := sin_slope hr.le ht' hs hts (by
        have hh := increasing hr.le hθ ht' hθt
        rw [hstat]; linarith [(abs_le.mp hband).1])
      rw [hstat,Real.sin_two_pi_sub] at hsin
      have hmul := mul_le_mul (hE t ht'.1 (hts.trans (le_max_left _ _))) hsin
        (mul_nonneg (div_nonneg hr.le Real.pi_pos.le) (sub_nonneg.mpr hts)) (exp_pos _).le
      rw [(hD t).deriv]
      dsimp [K]
      linarith only [mul_le_mul_of_nonneg_left hmul hr.le]
    simpa [f,K,E] using hm (left_mem_Icc.mpr h') (right_mem_Icc.mpr h') h'

private theorem horizontal_loss {r t u : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 (π/3))
    (hu : r*sin t ≤ u) : r^2*(1-cos t) ≤ u^2 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
  have hc := Real.cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith [ht.1,Real.pi_pos],
    by linarith [ht.2,Real.pi_pos]⟩
  have hh : 1-cos t ≤ (sin t)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t,
      mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one t))]
  have hpow := pow_le_pow_left₀ (mul_nonneg hr.le hs) hu 2
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg r)]

/-- On the first lobe the coefficient in the quadratic loss is uniformly
comparable to the Gaussian scale `r² exp r`. -/
theorem gaussian_loss_uniform {r s θ : ℝ} (hr : 9*π^2 ≤ r)
    (hs : s ∈ Icc 0 (π/3)) (hθ : θ ∈ Icc 0 (π/3))
    (hstat : q r s = 2*π) (hband : |q r θ-2*π| ≤ π/2) :
    g r θ + (r/2*exp (r-1)*(r/π))*(θ-s)^2 ≤ g r s := by
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hm : max s θ ∈ Icc 0 (π/3) := ⟨hs.1.trans (le_max_left _ _), max_le hs.2 hθ.2⟩
  have hb : r*sin (max s θ) ≤ 3*π := by
    rcases le_total s θ with h|h
    · rw [max_eq_right h]; unfold q at hband; linarith [(abs_le.mp hband).2,hθ.1, Real.pi_pos]
    · rw [max_eq_left h]; unfold q at hstat; linarith [hs.1,Real.pi_pos]
  have hl := horizontal_loss hrp hm hb
  have hxr : r-1 ≤ r*cos (max s θ) := by
    have : r*(r-r*cos (max s θ)) ≤ r*1 := by nlinarith
    exact (by linarith [le_of_mul_le_mul_left this hrp])
  have hK := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxr) (div_nonneg hrp.le (by norm_num : (0:ℝ) ≤ 2))
  have hK' := mul_le_mul_of_nonneg_right hK (div_nonneg hrp.le Real.pi_pos.le)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))).trans
    (gaussian_loss hrp hs hθ hstat hband)

/-- Envelope on the actual first-sheet solution of the Gould ODE. The linear
remainder comes from translation to the principal strip; the exponential
factor has the explicit Gaussian angular decay. -/
theorem first_sheet_envelope {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) {r s θ : ℝ} (hr : 9*π^2 ≤ r)
    (hs : s ∈ Icc 0 (π/3)) (hθ : θ ∈ Icc 0 (π/3)) (hstat : q r s = 2*π)
    (hband : |q r θ-2*π| ≤ π/2) (hy : |(circleMap 0 r θ).im-2*π| ≤ π) :
    ‖F (circleMap 0 r θ)‖ ≤ 1+r+π + (2*π)*
      exp (g r s - (r/2*exp (r-1)*(r/π))*(θ-s)^2) := by
  let z := circleMap 0 r θ
  let M := (2*π*Complex.I)*Complex.exp (Complex.exp z)
  have hre : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hz : ‖z‖ = r := by
    simp [z,circleMap_zero,Complex.norm_exp,Complex.mul_re,abs_of_pos hre]
  have h₁ := WindowAssembly.first_sheet hf hpos hy
  change ‖F z-M‖ ≤ 1+‖z‖+π at h₁
  rw [hz] at h₁
  have hnorm : ‖M‖ = (2*π)*exp (g r θ) := by
    rw [g_eq]
    simp [M,Complex.norm_exp,abs_of_pos Real.pi_pos,z]
  have h₂ := gaussian_loss_uniform hr hs hθ hstat hband
  calc
    ‖F z‖ = ‖(F z-M)+M‖ := by rw [sub_add_cancel]
    _ ≤ ‖F z-M‖+‖M‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h₁ (by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₂])) Real.two_pi_pos.le)

/-- Lower bound for the real exponent at the first upper saddle. -/
theorem saddle_lower {r s : ℝ} (hr : 100 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (hstat : q r s = 2*π) :
    exp (r-9*π^2/(2*r)+π^2/(4*r)) ≤ g r s := by
  have hrp : 0 < r := by linarith
  have hyb : r*sin s ≤ 2*π := by unfold q at hstat; linarith [hs.1]
  have hh := horizontal_loss hrp hs hyb
  let d := 4*π^2/r^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpi : π^2 ≤ 16 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num at h; exact h
  have hr2 : 10000 ≤ r^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hr 2
    norm_num at h; exact h
  have hdle : d ≤ 1/2 := by
    dsimp [d]; apply (div_le_iff₀ (sq_pos_of_pos hrp)).2
    linarith only [hpi,hr2]
  have hcos : 1-d ≤ cos s := by
    have hx : 1-cos s ≤ d := by
      apply (le_div_iff₀ (sq_pos_of_pos hrp)).2; nlinarith only [hh]
    linarith
  have hdec : exp (-2*d) ≤ cos s := by
    have h0 := Real.add_one_le_exp (2*d)
    have hp : 0 < 1+2*d := by linarith
    have h1 : (exp (2*d))⁻¹ ≤ (1+2*d)⁻¹ := inv_anti₀ hp (by linarith)
    rw [show -2*d = -(2*d) by ring,Real.exp_neg]
    apply h1.trans (_root_.le_trans _ hcos)
    apply (inv_le_iff_one_le_mul₀ hp).2
    nlinarith [mul_nonneg hd (sub_nonneg.mpr (show 2*d ≤ 1 by linarith))]
  let A := 9*π^2/(2*r)
  let e := π^2/(4*r)
  have hsmall : e ≤ 9*π^2/(2*r)-4*π^2/r-2*d := by
    apply sub_nonneg.mp
    have heq : 9*π^2/(2*r)-4*π^2/r-2*d-e = π^2*(r-32)/(4*r^2) := by
      dsimp [e,d]; field_simp; ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  have hg : exp (r-A+e) ≤ g r s := by
    have habsc : r-4*π^2/r ≤ r*cos s := by
      have hdiv : r-r*cos s ≤ 4*π^2/r := (le_div_iff₀ hrp).2 (by nlinarith only [hh])
      linarith
    have hlin : r-A+e ≤ r*cos s + -2*d := by dsimp [A] at *; linarith
    apply (Real.exp_le_exp.mpr hlin).trans
    rw [Real.exp_add]
    have hcosb : cos (r*sin s) = cos s := by
      have hs' : r*sin s = 2*π-s := by unfold q at hstat; linarith
      rw [hs',Real.cos_two_pi_sub]
    rw [g,hcosb]
    exact mul_le_mul_of_nonneg_left hdec (exp_pos _).le
  exact hg

/-- A simpler saddle lower bound sufficient for normalizing polynomial errors. -/
theorem saddle_floor {r s : ℝ} (hr : 100 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (hstat : q r s = 2*π) : exp (r-1) ≤ g r s := by
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  norm_num at hπ
  have hA : 9*π^2/(2*r) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*r)).2
    linarith
  have he : 0 ≤ π^2/(4*r) := by positivity
  exact (Real.exp_le_exp.mpr (by linarith only [hA,he])).trans (saddle_lower hr hs hstat)

/-- Explicit suppression of all sheets above height 3π relative to the first
saddle. The gap is of order exp(r)/r in the exponent of the integrand. -/
theorem high_sheet_gap {r s : ℝ} (hr : 100 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (hstat : q r s = 2*π) (z : ℂ) (hz : ‖z‖ ≤ r) (hy : 3*π ≤ |z.im|) :
    (Complex.exp z).re + exp (r-1)*(π^2/(4*r)) ≤ g r s := by
  let A := 9*π^2/(2*r)
  let e := π^2/(4*r)
  have hg : exp (r-A+e) ≤ g r s := saddle_lower hr hs hstat
  have hrp : 0 < r := by linarith
  have hpi : π^2 ≤ 16 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num at h; exact h
  have hA : A ≤ 1 := by
    dsimp [A]; apply (div_le_iff₀ (by positivity)).2
    linarith only [hpi,hr]
  have hout : (Complex.exp z).re ≤ exp (r-A) := by
    rw [Complex.exp_re]
    apply (mul_le_of_le_one_right (exp_pos _).le (Real.cos_le_one _)).trans
    apply Real.exp_le_exp.mpr
    convert Localization.circle_real_loss z hrp hz (by positivity : 0 ≤ 3*π) hy using 1
    dsimp [A]
    ring
  have hpo : 0 ≤ e := by dsimp [e]; positivity
  have he' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : r-1 ≤ r-A)) hpo
  have hE := mul_le_mul_of_nonneg_left (Real.add_one_le_exp e) (exp_pos (r-A)).le
  rw [Real.exp_add] at hg
  change (Complex.exp z).re + exp (r-1)*e ≤ g r s
  nlinarith only [he',hout,hE,hg]


/-- Every point of the first sheet in the right quadrant lies on this short angular arc. -/
theorem first_strip_angle {r θ : ℝ} (hr : 100 ≤ r) (hθ : θ ∈ Icc 0 (π/2))
    (hy : r*sin θ ≤ 3*π) : θ ≤ π/6 := by
  have hrp : 0 < r := by linarith
  by_contra! hh
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(π/2) ≤ π/6) hθ.2 hh.le
  rw [Real.sin_pi_div_six] at hsin
  linarith [mul_le_mul_of_nonneg_left hsin hrp.le,Real.pi_le_four]

/-- On the remainder of the first sheet in the right quadrant, the gap is
of order exp(r), larger than the loss required to discard the higher sheets. -/
theorem middle_tail_gap {r s θ : ℝ} (hr : 200 ≤ r) (hs : s ∈ Icc 0 (π/3))
    (hθ : θ ∈ Icc 0 (π/2)) (hstat : q r s = 2*π)
    (hy : r*sin θ ∈ Icc π (3*π)) (hband : π/2 ≤ |q r θ-2*π|) :
    g r θ + exp r/8 ≤ g r s := by
  have hrp : 0 < r := by linarith
  have hθ' := first_strip_angle (by linarith : 100 ≤ r) hθ hy.2
  have habs : π/3 ≤ |r*sin θ-2*π| := by
    have ht := abs_add_le θ (r*sin θ-2*π)
    rw [abs_of_nonneg hθ.1] at ht
    rw [q,add_sub_assoc] at hband
    linarith only [ht,hband,hθ']
  have habs' : |r*sin θ-2*π| ≤ π := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/3) habs' habs
  rw [Real.cos_pi_div_three,Real.cos_abs,Real.cos_sub_two_pi] at hc
  have hgθ : g r θ ≤ exp r/2 := by
    have hreal := mul_le_of_le_one_right hrp.le (Real.cos_le_one θ)
    have he := Real.exp_le_exp.mpr hreal
    unfold g
    linarith [mul_le_mul_of_nonneg_left hc (exp_pos (r*cos θ)).le]
  let A := 9*π^2/(2*r)
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  norm_num at hp
  have hA : A ≤ 3/8 := by dsimp [A]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hgs : exp r*(5/8) ≤ g r s := by
    apply le_trans _ (saddle_lower (by linarith : 100 ≤ r) hs hstat)
    have he : 5/8 ≤ exp (-A) := by linarith [Real.add_one_le_exp (-A)]
    calc
      _ ≤ exp r*exp (-A) := mul_le_mul_of_nonneg_left he (exp_pos _).le
      _ = exp (r-A) := by rw [← Real.exp_add,sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  linarith only [hgθ,hgs]


/-- The exponential never grows on the left semicircle before the outer exponential is applied. -/
theorem left_half (z : ℂ) (hz : z.re ≤ 0) : (Complex.exp z).re ≤ 1 := by
  rw [Complex.exp_re]
  exact (mul_le_of_le_one_right (exp_pos _).le (Real.cos_le_one _)).trans
    (Real.exp_le_one_iff.mpr hz)


/-- Minimum of the losses on the local Gaussian arc, the rest of the first
sheet, and every higher sheet. -/
def windowGap (r L : ℝ) := min ((r/2*exp (r-1)*(r/π))*L^2)
    (min (exp r/8) (exp (r-1)*(π^2/(4*r))))

private theorem sheetwise_norm {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) (z : ℂ) {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ 1+r+π+(r+π)*exp (Complex.exp z).re := by
  obtain ⟨w,k,hw,he⟩ := Localization.exists_sheet z
  let v : ℂ := (k:ℂ)*(2*π*Complex.I)
  change z = w+v at he
  have hvR : v.re = 0 := by simp [v,← mul_assoc]
  have hvI : ‖v‖ = |v.im| := by
    have hv : v = (v.im:ℂ)*Complex.I := by nth_rw 1 [← v.re_add_im]; rw [hvR]; simp
    calc ‖v‖ = ‖(v.im:ℂ)*Complex.I‖ := congrArg _ hv
         _ = _ := by simp
  have hwR : w.re = z.re := by rw [he, Complex.add_re,hvR,add_zero]
  have hvnorm : ‖v‖ ≤ r+π := by
    have hv : v.im = z.im-w.im := by rw [he,Complex.add_im]; ring
    rw [hvI,hv]
    exact (abs_sub _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans hz) hw)
  have hew : Complex.exp w = Complex.exp z := by
    rw [he,Complex.exp_add]; simp [v,Complex.exp_int_mul_two_pi_mul_I]
  have hsum := Localization.periodJump F hf w k
  change F (w+v) = F w + v * Complex.exp (Complex.exp w) at hsum
  rw [← he,hew] at hsum
  have hfwb : ‖F w‖ ≤ 1+r+π := by
    have h := Localization.principal_strip_bound hf hpos w hw
    rw [hwR] at h
    linarith [(Complex.abs_re_le_norm z).trans hz]
  rw [hsum]
  apply (norm_add_le _ _).trans (add_le_add hfwb ?_)
  rw [norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_right hvnorm (exp_pos _).le

/-- Uniform bound on the entire complement of the saddle window on the
actual upper Cauchy semicircle of a bounded-real-ray Gould solution. -/
theorem off_window {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) {r s θ L : ℝ} (hr : 200 ≤ r)
    (hs : s ∈ Icc 0 (π/3)) (hstat : q r s = 2*π) (hθ : θ ∈ Icc 0 π)
    (hL : 0 ≤ L) (hdist : L ≤ |θ-s|) :
    ‖F (circleMap 0 r θ)‖ ≤ 1+r+π+(r+π)*exp (max 1 (g r s-windowGap r L)) := by
  let z := circleMap 0 r θ
  have hrp : 0 < r := by linarith
  have hpi : π^2 ≤ 16 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num at h; exact h
  have hyr : z.im = r*sin θ := by simp [z,circleMap_zero,Complex.mul_im,Complex.exp_im,Complex.mul_re]
  have hxr : z.re = r*cos θ := by simp [z,circleMap_zero,Complex.mul_im,Complex.exp_re,Complex.mul_re]
  have hyn : 0 ≤ z.im := by rw [hyr]; exact mul_nonneg hrp.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hz : ‖z‖ = r := by simp [z,circleMap_zero,Complex.norm_exp,Complex.mul_re,abs_of_pos hrp]
  change ‖F z‖ ≤ _
  by_cases hbase : |z.im| ≤ π
  · have h := Localization.principal_strip_bound hf hpos z hbase
    have hre := (Complex.abs_re_le_norm z).trans hz.le
    apply h.trans
    linarith [mul_nonneg (by linarith [Real.pi_pos] : 0 ≤ r+π)
      (exp_pos (max 1 (g r s-windowGap r L))).le]
  apply (sheetwise_norm hf hpos z hz.le).trans
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  by_cases hright : θ ≤ π/2
  · apply le_trans _ (le_max_right _ _)
    by_cases hhigh : 3*π ≤ z.im
    · have hh := high_sheet_gap (by linarith : 100 ≤ r) hs hstat z hz.le (hhigh.trans (le_abs_self _))
      have hG : windowGap r L ≤ exp (r-1)*(π^2/(4*r)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hh,hG]
    have hfirst : r*sin θ ∈ Icc π (3*π) := by
      rw [abs_of_nonneg hyn] at hbase
      rw [← hyr]
      exact ⟨le_of_not_ge hbase,le_of_not_ge hhigh⟩
    change (Complex.exp (circleMap 0 r θ)).re ≤ _
    rw [← g_eq]
    by_cases hband : |q r θ-2*π| ≤ π/2
    · have hang := first_strip_angle (by linarith : 100 ≤ r) ⟨hθ.1,hright⟩ hfirst.2
      have hloss := gaussian_loss_uniform (by linarith : 9*π^2 ≤ r) hs
        ⟨hθ.1,by linarith [Real.pi_pos]⟩ hstat hband
      have hsq : L^2 ≤ (θ-s)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hL hdist 2
      have hG : windowGap r L ≤ (r/2*exp (r-1)*(r/π))*L^2 := min_le_left _ _
      have hW := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ r/2*exp (r-1)*(r/π))
      linarith only [hloss,hG,hW]
    · have hh := middle_tail_gap hr hs ⟨hθ.1,hright⟩ hstat hfirst (le_of_not_ge hband)
      have hG : windowGap r L ≤ exp r/8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hh,hG]
  · apply (left_half z _).trans (le_max_left _ _)
    rw [hxr]
    exact mul_nonpos_of_nonneg_of_nonpos hrp.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hright) (by linarith [hθ.2,Real.pi_pos]))


end
end KnuthGould.ArcLoss
