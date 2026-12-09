module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

/-! # Horizontal strips for the Gould differential equation

An integrating factor gives exact translation by a sheet and uniform control on its remainder.
Transport from the real axis to either edge of the central strip is contractive because the
real part of the inner exponential decreases along the vertical segment. -/

@[expose] public section

namespace KnuthGould.Localization

open Complex Set
open scoped Interval

noncomputable section

variable {F : ℂ → ℂ}

/-- The normalized solution, whose derivative is the periodic function `exp (-exp z)`. -/
def normalized (F : ℂ → ℂ) (z : ℂ) := exp (-(exp z)) * F z

theorem normalized_derivative (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z) (z : ℂ) :
    HasDerivAt (normalized F) (exp (-(exp z))) z := by
  convert (((hasDerivAt_exp z).neg.cexp).mul (hf z)) using 1
  · rfl
  · simp only [Pi.neg_apply]
    ring

private theorem derivative_on_line {g : ℂ → ℂ} {a d g' : ℂ} {t : ℝ}
    (h : HasDerivAt g g' (a + d * t)) :
    HasDerivAt (fun u : ℝ => g (a + d * u)) (g' * d) t := by
  have q : HasDerivAt (fun w : ℂ => a + d * w) d (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).const_mul d).const_add a)
  exact (h.comp (t : ℂ) q).comp_ofReal

/-- Variation of constants on a segment, written with the multiplier measured relative to
the terminal point. This keeps its norm bounded by one on the central vertical paths. -/
theorem segment_transport (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z) (a d : ℂ) :
    F (a+d) - exp (exp (a+d) - exp a) * F a =
    ∫ t in (0:ℝ)..1, exp (exp (a+d) - exp (a+d*t)) * d := by
  let g := fun w : ℂ => exp (exp (a+d) - exp w) * F w
  have h (w : ℂ) : HasDerivAt g (exp (exp (a+d) - exp w)) w := by
    convert (((hasDerivAt_exp w).const_sub (exp (a+d))).cexp.mul (hf w)) using 1
    ring
  have hc : Continuous (fun t : ℝ => exp (exp (a+d) - exp (a+d*t)) * d) := by fun_prop
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun t _ => derivative_on_line (a:=a) (d:=d) (h (a+d*t)))
    (hc.intervalIntegrable _ _)
  simpa [g] using eqn.symm

/-- Segment norm estimate when the real part of the inner exponential is minimized at
the terminal point. -/
theorem segment_bound (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z) (a d : ℂ)
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1, (exp (a+d)).re ≤ (exp (a+d*t)).re) :
    ‖F (a+d)‖ ≤ ‖F a‖ + ‖d‖ := by
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖exp (exp (a+d) - exp (a+d*t))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re]
    exact sub_nonpos.mpr (hmin t ht)
  have hj : ‖∫ t in (0:ℝ)..1, exp (exp (a+d) - exp (a+d*t)) * d‖ ≤ ‖d‖ := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖d‖) ?_)
    · simp
    · intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hx t ⟨ht.1.le,ht.2⟩)
  have h0 : ‖exp (exp (a+d) - exp a)‖ ≤ 1 := by simpa using hx 0 ⟨le_rfl,zero_le_one⟩
  have hA := segment_transport hf a d
  calc
    ‖F (a+d)‖ =
        ‖exp (exp (a+d) - exp a) * F a +
          (∫ t in (0:ℝ)..1, exp (exp (a+d) - exp (a+d*t)) * d)‖ := by
            rw [← hA]; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h0) hj)

/-- Control on the whole closed principal strip using only values on the positive real ray. -/
theorem principal_strip_bound (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) (z : ℂ) (hz : |z.im| ≤ Real.pi) :
    ‖F z‖ ≤ 1 + |z.re| + |z.im| := by
  have hreal : ‖F (z.re : ℂ)‖ ≤ 1 + |z.re| := by
    by_cases hr : 0 ≤ z.re
    · linarith [hpos z.re hr, abs_nonneg z.re]
    · have h := segment_bound hf 0 (z.re:ℂ) (by
        intro t ht
        simp only [zero_add, ← Complex.ofReal_mul, Complex.exp_re,
          Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero, mul_one]
        apply Real.exp_le_exp.mpr
        have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (sub_nonneg.mpr ht.2)
        nlinarith)
      simp only [zero_add, Complex.norm_real, Real.norm_eq_abs] at h
      exact h.trans (add_le_add (by simpa using hpos 0 le_rfl) le_rfl)
  have h := segment_bound hf (z.re:ℂ) ((z.im:ℂ)*I) (by
    intro t ht
    have he : (z.re:ℂ) + (z.im:ℂ)*I*t = (z.re:ℂ) + ((z.im*t : ℝ):ℂ)*I := by push_cast; ring
    rw [he, Complex.exp_re, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← Real.cos_abs z.im, ← Real.cos_abs (z.im*t)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hz
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2)
  rw [Complex.re_add_im] at h
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (add_le_add hreal le_rfl)

private theorem period_mean (z : ℂ) :
    (∫ t in (0:ℝ)..2*Real.pi, exp (-(exp (z+I*t)))) = (2*Real.pi:ℝ) := by
  let f := fun w : ℂ => exp (-(exp z)*w)
  have hd : Differentiable ℂ f := by dsimp [f]; fun_prop
  have hm := DiffContOnCl.circleAverage (c:=(0:ℂ)) (R:=(1:ℝ)) hd.diffContOnCl
  have he (t : ℝ) : f (circleMap 0 1 t) = exp (-(exp (z+I*t))) := by
    simp [f, circleMap, Complex.exp_add, mul_comm I (t:ℂ)]
  rw [Real.circleAverage_def] at hm
  simp_rw [he] at hm
  have hz : f 0 = 1 := by simp [f]
  rw [hz, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀] at hm
  · simpa using hm
  · exact_mod_cast Real.two_pi_pos.ne'

/-- Exact additive jump of any solution of the Gould equation through any number of sheets. -/
theorem periodJump (F : ℂ → ℂ) (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z)
    (z : ℂ) (k : ℤ) :
    F (z + (k:ℂ) * (2 * Real.pi * I)) =
      F z + (k:ℂ) * (2 * Real.pi * I) * exp (exp z) := by
  let τ : ℂ := 2 * Real.pi * I
  have hper : Function.Periodic (fun w => normalized F w - w) τ := by
    intro w
    have hc : Continuous (fun t : ℝ => exp (-(exp (w+I*t))) * I) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi)
      (fun t _ => derivative_on_line (a:=w) (d:=I) (normalized_derivative hf (w+I*t)))
      (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const, period_mean] at h
    push_cast at h
    dsimp [τ]
    simp only [mul_zero, add_zero] at h
    rw [show I*(2*(Real.pi:ℂ)) = 2*(Real.pi:ℂ)*I by ring] at h
    linear_combination -h
  have h := hper.zsmul k z
  change normalized F (z + k • τ) - (z + k • τ) = normalized F z - z at h
  rw [zsmul_eq_mul] at h
  have hpe : exp (z + (k:ℂ)*τ) = exp z := by
    simp [τ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  unfold normalized at h
  rw [hpe] at h
  have hprod := congrArg (fun q : ℂ => exp (exp z) * q) h
  simp only [mul_sub, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul] at hprod
  change F (z + (k:ℂ) * τ) = F z + (k:ℂ)*τ * exp (exp z)
  linear_combination hprod

/-- The uniform error after removal of the exact exponential contribution of the sheet. -/
theorem sheet_bound (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1)
    (z : ℂ) (hz : |z.im| ≤ Real.pi) (k : ℤ) :
    ‖F (z + (k:ℂ) * (2 * Real.pi * I)) -
      (k:ℂ) * (2 * Real.pi * I) * exp (exp z)‖ ≤ 1 + |z.re| + |z.im| := by
  rw [periodJump F hf, add_sub_cancel_right]
  exact principal_strip_bound hf hpos z hz

/-- A point above height `u` loses at least `u²/(2r)` in real part on the circle of radius `r`. -/
theorem circle_real_loss {r u : ℝ} (z : ℂ) (hr : 0 < r) (hz : ‖z‖ ≤ r)
    (hu : 0 ≤ u) (hy : u ≤ |z.im|) : z.re ≤ r - u^2 / (2*r) := by
  have hy₂ : u^2 ≤ z.im^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ hu hy 2)
  have hrad := Complex.sq_norm_sub_sq_re z
  have ht := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hdiv : u^2 / (2*r) ≤ r-z.re := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (r-z.re)]
  linarith

/-- Outside the principal strip the exponential multiplier satisfies an explicit angular bound.
The height cutoff `2π−η` separates the radial loss from the fixed cosine loss. -/
theorem outer_exponent_bound (z : ℂ) {r η : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r)
    (hη₀ : 0 ≤ η) (hη : η ≤ Real.pi / 2) (hy : Real.pi ≤ |z.im|) :
    (Complex.exp z).re ≤ max (Real.exp (r - (2*Real.pi-η)^2/(2*r)))
                              (Real.exp r * Real.cos η) := by
  by_cases h : 2*Real.pi-η ≤ |z.im|
  · apply le_trans _ (le_max_left _ _)
    rw [Complex.exp_re]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
      (Real.exp_le_exp.mpr (circle_real_loss z hr hz (by linarith [Real.pi_pos]) h))
  · apply le_trans _ (le_max_right _ _)
    have hc : Real.cos z.im ≤ Real.cos η := by
      rw [← Real.cos_abs, ← Real.cos_two_pi_sub |z.im|]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hη₀ (by linarith) (by linarith)
    have hc₀ : 0 ≤ Real.cos η := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hη⟩
    rw [Complex.exp_re]
    exact (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)) hc₀)

/-- Choose a translate in the closed principal strip for every complex argument. -/
theorem exists_sheet (z : ℂ) : ∃ (w : ℂ) (k : ℤ), |w.im| ≤ Real.pi ∧
    z = w + (k:ℂ)*(2*Real.pi*I) := by
  let k := round (z.im/(2*Real.pi))
  let w := z-(k:ℂ)*(2*Real.pi*I)
  refine ⟨w,k,?_,by simp [w]⟩
  have h := abs_sub_round (z.im/(2*Real.pi))
  have hm := mul_le_mul_of_nonneg_right h Real.two_pi_pos.le
  have habs : |(z.im/(2*Real.pi)-(k:ℝ))*(2*Real.pi)| ≤ 1/2*(2*Real.pi) := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]; exact hm
  have he : (z.im/(2*Real.pi)-(k:ℝ))*(2*Real.pi) = z.im-(k:ℝ)*(2*Real.pi) := by
    rw [sub_mul,div_mul_cancel₀ _ Real.two_pi_pos.ne']
  rw [he] at habs
  simpa [w, ← mul_assoc] using (show |z.im-(k:ℝ)*(2*Real.pi)| ≤ Real.pi by linarith)

/-- Explicit maximum-modulus bound for a solution bounded by one on the positive real axis.
The two terms in the maximum arise from the height and the angle of an outer-strip point. -/
theorem circle_bound (hf : ∀ z, HasDerivAt F (1 + exp z * F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) (z : ℂ) {r η : ℝ}
    (hr : 0 < r) (hz : ‖z‖ ≤ r) (hη₀ : 0 ≤ η) (hη : η ≤ Real.pi / 2) :
    ‖F z‖ ≤ 1+r+Real.pi + (r+Real.pi) *
      Real.exp (max (Real.exp (r - (2*Real.pi-η)^2/(2*r))) (Real.exp r * Real.cos η)) := by
  by_cases hp : |z.im| ≤ Real.pi
  · have hmain := principal_strip_bound hf hpos z hp
    have hpoly : 1 + |z.re| + |z.im| ≤ 1+r+Real.pi := by
      linarith [(Complex.abs_re_le_norm z).trans hz]
    exact (hmain.trans hpoly).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨w,k,hw,he⟩ := exists_sheet z
    let v : ℂ := (k:ℂ)*(2*Real.pi*I)
    change z = w+v at he
    have hvR : v.re = 0 := by simp [v,← mul_assoc]
    have hvI : ‖v‖ = |v.im| := by
      have hv : v = (v.im:ℂ)*I := by nth_rw 1 [← v.re_add_im]; rw [hvR]; simp
      calc ‖v‖ = ‖(v.im:ℂ)*I‖ := congrArg _ hv
           _ = _ := by simp
    have hwR : w.re = z.re := by rw [he, Complex.add_re,hvR,add_zero]
    have hvnorm : ‖v‖ ≤ r+Real.pi := by
      have hv : v.im = z.im-w.im := by rw [he,Complex.add_im]; ring
      rw [hvI,hv]
      exact (abs_sub _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans hz) hw)
    have hew : exp w = exp z := by
      rw [he,Complex.exp_add]; simp [v,Complex.exp_int_mul_two_pi_mul_I]
    have hsum := periodJump F hf w k
    change F (w+v) = F w + v * exp (exp w) at hsum
    rw [← he,hew] at hsum
    have hfwb : ‖F w‖ ≤ 1+r+Real.pi := by
      have h := principal_strip_bound hf hpos w hw
      rw [hwR] at h
      linarith [(Complex.abs_re_le_norm z).trans hz]
    rw [hsum]
    apply (norm_add_le _ _).trans (add_le_add hfwb ?_)
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_mul hvnorm (Real.exp_le_exp.mpr (outer_exponent_bound z hr hz hη₀ hη
      (le_of_not_ge hp))) (Real.exp_pos _).le (by positivity)

end
end KnuthGould.Localization
