import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Euler–Gompertz as the improper Riemann integral of `exp(1-exp x)`. -/

namespace KnuthGould.Integral

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def kernel (x : ℝ) := exp (1 - exp x)
def primitive (x : ℝ) := ∫ t in (0 : ℝ)..x, kernel t
def delta : ℝ := sSup (range primitive)
def solution (x : ℝ) := (primitive x - delta) / kernel x

theorem kernel_pos (x : ℝ) : 0 < kernel x := Real.exp_pos _
theorem kernel_deriv (x : ℝ) : HasDerivAt kernel (-exp x * kernel x) x := by
  convert (((Real.hasDerivAt_exp x).const_sub (1 : ℝ)).exp) using 1 <;> first | rfl | (simp [kernel]; ring)

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (kernel x) x := by
  have hc : Continuous kernel := continuous_iff_continuousAt.mpr fun z => (kernel_deriv z).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_mono : Monotone primitive :=
  monotone_of_deriv_nonneg (fun x => (primitive_deriv x).differentiableAt)
    (fun x => by rw [(primitive_deriv x).deriv]; exact (kernel_pos x).le)

private theorem tail_antitone : AntitoneOn (fun x => primitive x + kernel x) (Ici 0) := by
  have h (x : ℝ) := (primitive_deriv x).add (kernel_deriv x)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
  · exact fun x _ => (h x).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (primitive + kernel) x ≤ 0
    rw [(h x).deriv]
    have hx' : 0 ≤ x := interior_subset hx
    have hx'' : 1 ≤ exp x := Real.one_le_exp hx'
    nlinarith [kernel_pos x, mul_nonneg (sub_nonneg.mpr hx'') (kernel_pos x).le]

private theorem tail_majorant {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    primitive y ≤ primitive x + kernel x := by
  by_cases hy : y ≤ x
  · linarith [primitive_mono hy, kernel_pos x]
  · have h := tail_antitone (show x ∈ Ici 0 from hx)
        (show y ∈ Ici 0 from hx.trans (le_of_not_ge hy)) (le_of_not_ge hy)
    linarith [kernel_pos y]

private theorem bounded_primitive : BddAbove (range primitive) :=
  ⟨_, fun _ ⟨y,hy⟩ => hy ▸ tail_majorant (x := 0) le_rfl y⟩

/-- Convergence of the defining truncated integrals to `delta`. -/
theorem tends_integral : Tendsto primitive atTop (𝓝 delta) := by
  simpa [delta, sSup_range] using tendsto_atTop_ciSup primitive_mono bounded_primitive

theorem solution_zero : solution 0 = -delta := by simp [solution, primitive, kernel]

theorem solution_bounded (x : ℝ) (hx : 0 ≤ x) : |solution x| ≤ 1 := by
  have hu : delta ≤ primitive x + kernel x :=
    csSup_le (range_nonempty _) (fun _ ⟨y,hy⟩ => hy ▸ tail_majorant hx y)
  have hl : primitive x ≤ delta := le_csSup bounded_primitive (mem_range_self x)
  rw [abs_le, solution]
  constructor
  · apply (le_div_iff₀ (kernel_pos _)).2; linarith
  · apply (div_le_iff₀ (kernel_pos _)).2; linarith [kernel_pos x]

theorem solution_deriv (x : ℝ) : HasDerivAt solution (1 + exp x * solution x) x := by
  have h := ((primitive_deriv x).sub_const delta).div (kernel_deriv x) (kernel_pos x).ne'
  convert h using 1 <;> first | rfl | (simp only [solution]; field_simp [(kernel_pos x).ne']; ring)

end
end KnuthGould.Integral
