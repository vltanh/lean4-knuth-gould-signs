module

public import KnuthGould.ArcLoss
public import KnuthGould.SaddleWindow

/-! The saddle window lies inside the true upper semicircle. -/

@[expose] public section
namespace KnuthGould.SaddleWindow
open Filter Real Set Saddle ArcLoss
open scoped Topology
noncomputable section

theorem arc_data : ∀ᶠ x : ℝ in atTop,
    (upperAt x).arg ∈ Icc 0 (π/3) ∧ q (radius x) (upperAt x).arg = 2*π ∧
    width x ≤ (upperAt x).arg ∧ width x ≤ π-(upperAt x).arg ∧
    |(upperAt x).im-2*π| + radius x*width x ≤ π ∧ x ≤ radius x*exp (radius x) := by
  filter_upwards [admissible,saddle_eq,eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (logIndex 1)] with x hd he hx hl
  let u := parameter (log x)
  have hu : 1 ≤ u := (parameter_spec hl).1
  have harg : (upperAt x).arg = angle u := saddle_arg (by linarith : 0<u)
  have hm := saddle_angle_mem hu
  have hq : q (radius x) (angle u) = 2*π := saddle_stationary (by linarith : 0<u)
  rw [harg]
  refine ⟨hm,hq,?_,?_,?_,?_⟩
  · have hs := mul_le_mul_of_nonneg_left (Real.sin_le hm.1) (norm_nonneg (upperAt x))
    unfold q at hq
    have hbig : 1 ≤ radius x * angle u := by
      change radius x * sin (angle u) ≤ radius x * angle u at hs
      linarith [hm.2,Real.two_le_pi]
    exact (le_of_mul_le_mul_left (hd.2.2.1.trans hbig) (by linarith [hd.1] : 0 < radius x))
  · have hsmall : width x ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right hd.1 hd.2.1
      linarith [hd.2.2.1]
    linarith [hm.2,Real.two_le_pi]
  · have him : (upperAt x).im = 2*π-angle u := rfl
    rw [him,sub_sub_cancel_left,abs_neg,abs_of_nonneg hm.1]
    linarith [hm.2,hd.2.2.1,Real.two_le_pi]
  · have hh := congrArg norm he
    rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hh
    exact hh.symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Complex.re_le_norm (upperAt x))) (norm_nonneg (upperAt x)))

end
end KnuthGould.SaddleWindow
