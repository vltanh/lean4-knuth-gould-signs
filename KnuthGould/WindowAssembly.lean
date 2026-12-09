module

public import KnuthGould.Localization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Positivity

/-! Splitting the upper arc into a single exponential sheet and two tails. -/

@[expose] public section
namespace KnuthGould.WindowAssembly
open Real Complex Set MeasureTheory
noncomputable section

/-- On the first upper sheet, the ODE solution differs from its principal
exponential term by at most a linear function of the circle radius. -/
theorem first_sheet {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) {w : ℂ} (hy : |w.im-2*Real.pi| ≤ Real.pi) :
    ‖F w - (2*Real.pi*I)*Complex.exp (Complex.exp w)‖ ≤ 1+‖w‖+Real.pi := by
  let τ : ℂ := 2*Real.pi*I
  have hi : τ.im = 2*Real.pi := by simp [τ,Complex.mul_im,Complex.mul_re]
  have hr : τ.re = 0 := by simp [τ,Complex.mul_im,Complex.mul_re]
  have hh : |(w-τ).im| ≤ Real.pi := by simpa [Complex.sub_im,hi] using hy
  have he : Complex.exp (w-τ) = Complex.exp w := by
    rw [Complex.exp_sub]
    simp [τ, Complex.exp_two_pi_mul_I]
  have h := Localization.sheet_bound hf hpos (w-τ) hh 1
  simp only [Int.cast_one,one_mul] at h
  change ‖F (w-τ+τ) - τ*Complex.exp (Complex.exp (w-τ))‖ ≤ _ at h
  rw [sub_add_cancel,he,Complex.sub_re,hr,sub_zero] at h
  change ‖F w - τ*Complex.exp (Complex.exp w)‖ ≤ _
  linarith [Complex.abs_re_le_norm w]

/-- Separate the price of the two discarded tails from the approximation
on the central interval. The desired comparison integral may include the
Gaussian or any higher-order correction. -/
theorem split_error {a b c d M P E : ℝ} {f g : ℝ → ℂ} {T : ℂ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hf : Continuous f) (hg : Continuous g)
    (hleft : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) (hright : ∀ t ∈ Icc c d, ‖f t‖ ≤ M)
    (hcenter : ∀ t ∈ Icc b c, ‖f t-g t‖ ≤ P)
    (happrox : ‖(∫ t in b..c, g t) - T‖ ≤ E) :
    ‖(∫ t in a..d, f t) - T‖ ≤ M*((b-a)+(d-c)) + P*(c-b) + E := by
  have bound {h : ℝ → ℂ} {l r K : ℝ} (hlr : l ≤ r) (hk : ∀ t ∈ Icc l r, ‖h t‖ ≤ K) :
      ‖∫ t in l..r, h t‖ ≤ K*(r-l) := by
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const (f := h) (a := l) (b := r)
      (fun t ht => hk t (Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hlr] using ht)))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hlr)] using ht
  have h1 := bound hab hleft
  have h2 := bound hbc hcenter
  have h3 := bound hcd hright
  have hac := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a b) (hf.intervalIntegrable (μ := volume) b c)
  have had := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a c) (hf.intervalIntegrable (μ := volume) c d)
  have hdif := intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) b c)
    (hg.intervalIntegrable (μ := volume) b c)
  have eqn : (∫ t in a..d, f t)-T =
      (∫ t in a..b, f t)+(∫ t in b..c, f t-g t)+((∫ t in b..c,g t)-T)+(∫ t in c..d, f t) := by
    rw [← had,← hac,hdif]; abel
  rw [eqn]
  calc
    _ ≤ ((‖∫ t in a..b, f t‖+‖∫ t in b..c, f t-g t‖)+‖(∫ t in b..c,g t)-T‖)+‖∫ t in c..d, f t‖ := by
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

end
end KnuthGould.WindowAssembly
