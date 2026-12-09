module

public import KnuthGould.SaddleWindow
public import Mathlib.Algebra.Order.Floor.Ring

/-! Gaussian contractions at the first two orders and the integer rounding
consequence of bracketing a true simple crossing between two predictions. -/

@[expose] public section
namespace KnuthGould.CorrectedCrossings
open Filter Real Saddle SaddleWindow
open scoped Topology
noncomputable section

def p2 (s : ℂ) := s^2 + 3*s + 1
def p3 (s : ℂ) := s^3 + 6*s^2 + 7*s + 1
def p4 (s : ℂ) := s^4 + 10*s^3 + 25*s^2 + 15*s + 1
def p5 (s : ℂ) := s^5 + 15*s^4 + 65*s^3 + 90*s^2 + 31*s + 1

/-- First coefficient from the quartic and paired cubic terms. -/
def first (s : ℂ) :=
  p3 s / (8*(1+s)^2) - 5*(p2 s)^2 / (24*(1+s)^3)

/-- Second coefficient from the five even Gaussian contractions of weight four. -/
def second (s : ℂ) :=
  -(p5 s) / (48*(1+s)^3) + 7*p2 s*p4 s / (48*(1+s)^4) +
    35*(p3 s)^2 / (384*(1+s)^4) - 35*(p2 s)^2*p3 s / (64*(1+s)^5) +
    385*(p2 s)^4 / (1152*(1+s)^6)

def firstTail (t : ℂ) := (-t+7*t^2-5*t^3)/24

def secondTail (t : ℂ) :=
  (-2*t - 113*t^2 + 92*t^3 + 539*t^4 - 910*t^5 + 385*t^6)/1152

theorem first_rational (s : ℂ) (hs : 1+s ≠ 0) :
    first s = -(2*s^4+9*s^3+16*s^2+6*s+2)/(24*(1+s)^3) := by
  unfold first p2 p3
  field_simp [hs]; ring

theorem second_rational (s : ℂ) (hs : 1+s ≠ 0) :
    second s = (4*s^8-12*s^7-143*s^6-384*s^5-588*s^4-636*s^3+100*s^2+24*s+4) /
      (1152*(1+s)^6) := by
  unfold second p2 p3 p4 p5
  field_simp [hs]; ring

theorem first_decomposition (s : ℂ) (hs : 1+s ≠ 0) :
    first s = -s/12-1/8+firstTail (1+s)⁻¹ := by
  rw [first_rational s hs]
  unfold firstTail
  field_simp [hs]; ring

theorem second_decomposition (s : ℂ) (hs : 1+s ≠ 0) :
    second s = s^2/288-s/32+13/1152+secondTail (1+s)⁻¹ := by
  rw [second_rational s hs]
  unfold secondTail
  field_simp [hs]; ring

private theorem inverse_limit :
    Tendsto (fun x : ℝ => (1+upperAt x)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => ‖1+upperAt x‖) atTop atTop := by
    apply tendsto_atTop_mono (fun x => ?_) real_top
    have h := Complex.re_le_norm (1+upperAt x)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp ht)

private theorem one_add_ne : ∀ᶠ x : ℝ in atTop, 1+upperAt x ≠ 0 := by
  filter_upwards [real_top.eventually_gt_atTop 0] with x hx
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hr
  linarith

theorem first_im_limit :
    Tendsto (fun x : ℝ => (first (upperAt x)).im) atTop (𝓝 (-π/6)) := by
  have hc : Continuous (fun z : ℂ => (firstTail z).im) := by unfold firstTail; fun_prop
  have ht : Tendsto (fun x : ℝ => (firstTail (1+upperAt x)⁻¹).im) atTop (𝓝 0) := by
    simpa [Function.comp_def, firstTail] using hc.continuousAt.tendsto.comp inverse_limit
  have hl := ((height_lim.neg.div_const 12).add ht)
  convert hl.congr' _ using 1
  · congr 1; ring
  · filter_upwards [one_add_ne] with x hx
    rw [first_decomposition _ hx]
    simp

theorem second_im_over_real_limit :
    Tendsto (fun x : ℝ => (second (upperAt x)).im / (upperAt x).re)
      atTop (𝓝 (π/72)) := by
  have hc : Continuous (fun z : ℂ => (secondTail z).im) := by unfold secondTail; fun_prop
  have ht : Tendsto (fun x : ℝ => (secondTail (1+upperAt x)⁻¹).im) atTop (𝓝 0) := by
    simpa [Function.comp_def, secondTail] using hc.continuousAt.tendsto.comp inverse_limit
  have hi := tendsto_inv_atTop_zero.comp real_top
  have hl := (height_lim.div_const 144).sub ((height_lim.div_const 32).mul hi)
  have h := hl.add (ht.mul hi)
  convert h.congr' _ using 1
  · congr 1; ring
  · filter_upwards [one_add_ne,real_top.eventually_gt_atTop 0] with x hx hr
    rw [second_decomposition _ hx]
    simp [pow_two,Complex.mul_im]
    field_simp [hr.ne']; ring

/-- The imaginary part of the second coefficient grows on the logarithmic scale. -/
theorem second_im_over_log_limit :
    Tendsto (fun x : ℝ => (second (upperAt x)).im / log x) atTop (𝓝 (π/72)) := by
  have hp := parameter_top.comp Real.tendsto_log_atTop
  have hl : Tendsto (fun x => log x / (upperAt x).re) atTop (𝓝 1) := by
    apply (logIndex_ratio.comp hp).congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x hx
    dsimp [Function.comp_def, upperAt, saddle]
    rw [(parameter_spec hx).2]
  have h := second_im_over_real_limit.div hl one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [real_top.eventually_gt_atTop 0] with x hx
  change ((second (upperAt x)).im / (upperAt x).re) / (log x / (upperAt x).re) = _
  field_simp [hx.ne']

/-- The signed position of a sample relative to an increasing simple crossing. -/
def crossingVote (cross sample : ℝ) : ℤ :=
  if sample < cross then -1 else if cross < sample then 1 else 0

/-- Includes zeros at both endpoints, so integer roots need no special convention. -/
theorem disagree_iff {corrected actual sample : ℝ} (h : corrected < actual) :
    crossingVote corrected sample ≠ crossingVote actual sample ↔
    corrected ≤ sample ∧ sample ≤ actual := by
  unfold crossingVote
  split_ifs <;> grind

theorem bracket_agreement {corrected actual leading sample : ℝ}
    (hc : corrected < actual) (hl : actual < leading)
    (h : crossingVote corrected sample = crossingVote leading sample) :
    crossingVote corrected sample = crossingVote actual sample := by
  by_contra hn
  have hm := (disagree_iff hc).mp hn
  exact (disagree_iff (hc.trans hl)).mpr ⟨hm.1, hm.2.trans hl.le⟩ h

/-- In a window shorter than one, only the ceiling of its left endpoint can fail. -/
theorem exceptional_integer_iff {corrected actual : ℝ} (n : ℤ)
    (hc : corrected < actual) (hg : actual-corrected < 1) :
    crossingVote corrected n ≠ crossingVote actual n ↔
    n = ⌈corrected⌉ ∧ (n : ℝ) ≤ actual := by
  rw [disagree_iff hc]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(Int.ceil_eq_iff.mpr ⟨by linarith, h₁⟩).symm, h₂⟩
  · rintro ⟨rfl,h₂⟩
    exact ⟨Int.le_ceil _,h₂⟩

end
end KnuthGould.CorrectedCrossings
