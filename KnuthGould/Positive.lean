module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Forward persistence in the positive orthant -/

@[expose] public section

namespace KnuthGould

open Set Filter
open scoped Topology

/-- If all coordinates start positive and have nonnegative derivatives wherever
the vector is strictly positive on the nonnegative axis, every coordinate stays
at least as large as its initial value. -/
theorem positive_orthant_persistence {ι : Type*} [Fintype ι] (v : ι → ℝ → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (v i)) (h0 : ∀ i, 0 < v i 0)
    (hderiv : ∀ x, 0 ≤ x → (∀ j, 0 < v j x) → ∀ i, 0 ≤ deriv (v i) x) :
    ∀ x, 0 ≤ x → ∀ i, v i 0 ≤ v i x := by
  intro x hx
  let S : Set ℝ := ⋂ i, {z | v i 0 ≤ v i z}
  let P : Set ℝ := ⋂ i, {z | 0 < v i z}
  have hS : IsClosed S := isClosed_iInter fun i => isClosed_le continuous_const (hdiff i).continuous
  have hP : IsOpen P := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hdiff i).continuous
  have hzero : (0 : ℝ) ∈ S := mem_iInter.mpr fun i => (le_refl (v i 0) : v i 0 ≤ v i 0)
  have hgood : x ∈ S := by
    apply (hS.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt hzero hx
    intro t ht
    have htP : t ∈ P := mem_iInter.mpr fun i => (h0 i).trans_le (mem_iInter.mp ht.1 i)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP t htP
    let u := min x (t + ε / 2)
    have htu : t < u := lt_min ht.2.2 (by linarith)
    have hup : u ≤ t + ε/2 := min_le_right _ _
    have hsub : Icc t u ⊆ P := by
      intro z hz
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      have hz' := hz.2.trans hup
      linarith
    refine ⟨u, mem_iInter.mpr (fun i => ?_), htu, min_le_left _ _⟩
    change v i 0 ≤ v i u
    have hti : v i 0 ≤ v i t := mem_iInter.mp ht.1 i
    apply hti.trans
    apply monotoneOn_of_deriv_nonneg (convex_Icc t u) (hdiff i).continuous.continuousOn
      (hdiff i).differentiableOn _ (left_mem_Icc.mpr htu.le) (right_mem_Icc.mpr htu.le) htu.le
    intro z hz
    have hzt : z ∈ Icc t u := interior_subset hz
    exact hderiv z (ht.2.1.trans hzt.1) (fun j => mem_iInter.mp (hsub hzt) j) i
  exact fun i => mem_iInter.mp hgood i

end KnuthGould
