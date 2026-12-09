module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three-valued sine sign comparisons on an ordered interval shorter than π. -/

@[expose] public section
namespace KnuthGould.PhaseVerdict
open Real

/-- Equal sine signs at the ends of a short arc persist at every interior
point. The statement uses the real sign function, which includes zero. -/
theorem sign_between {x z y : ℝ} (hxz : x < z) (hzy : z < y) (hwidth : y-x < π)
    (h : sign (sin x) = sign (sin y)) : sign (sin x) = sign (sin z) := by
  have hD := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hxz.trans hzy)) hwidth
  have hL := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hzy) (by linarith : y-z < π)
  have hR := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxz) (by linarith : z-x < π)
  have hid : sin z * sin (y-x) = sin x * sin (y-z) + sin y * sin (z-x) := by
    simp only [sin_sub]
    ring
  rcases lt_trichotomy (sin x) 0 with hx | hx | hx
  · have hy : sin y < 0 := by
      unfold Real.sign at h
      split_ifs at h <;> linarith
    have hz : sin z < 0 := by
      by_contra! hn
      have hleft := mul_nonneg hn hD.le
      have hright := add_neg (mul_neg_of_neg_of_pos hx hL) (mul_neg_of_neg_of_pos hy hR)
      linarith
    simp [sign_of_neg hx, sign_of_neg hz]
  · have hy : sin y = 0 := Real.sign_eq_zero_iff.mp (by simpa [hx] using h.symm)
    rw [hx, hy, zero_mul, zero_mul, add_zero] at hid
    have hz := (mul_eq_zero.mp hid).resolve_right hD.ne'
    simp [hx, hz]
  · have hy : 0 < sin y := by
      unfold Real.sign at h
      split_ifs at h <;> linarith
    have hz : 0 < sin z := by
      by_contra! hn
      have hleft := mul_nonpos_of_nonpos_of_nonneg hn hD.le
      have hright := add_pos (mul_pos hx hL) (mul_pos hy hR)
      linarith
    simp [sign_of_pos hx, sign_of_pos hz]

/-- The two verdicts for ordered model phases and the actual Gould phase.
Endpoint and interior zeros are included in the comparisons. -/
theorem corrected_sign_verdicts {first second third actual : ℝ}
    (h₃ : third < actual) (h₂ : actual < second) (h₁ : second < first)
    (hwidth : first-third < π) :
    (sign (sin first) ≠ sign (sin second) → sign (sin first) ≠ sign (sin actual)) ∧
    (sign (sin first) = sign (sin third) → sign (sin first) = sign (sin actual)) := by
  constructor
  · intro hd heq
    exact hd (heq.trans (sign_between h₂ h₁ (by linarith) heq.symm))
  · intro heq
    exact heq.trans (sign_between h₃ (h₂.trans h₁) hwidth heq.symm)

end KnuthGould.PhaseVerdict
