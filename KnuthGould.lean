module

public import GouldScalarRuns
public import KnuthGould.Amplitude
public import KnuthGould.Certificate
public import KnuthGould.Classical
public import KnuthGould.Contour
public import KnuthGould.ExactCycles
public import KnuthGould.Identification
public import KnuthGould.Interlace
public import KnuthGould.LocalModel
public import KnuthGould.PhaseDerivative
public import KnuthGould.SaddleGeometry
public import KnuthGould.ScalarPeak
public import KnuthGould.Sharp
public import KnuthGould.Sharpness
public import KnuthGould.WindowAssembly

/-! Public statements for the printed Gould triangle and its integral parameter. -/

@[expose] public section

namespace KnuthGould

/-- Uniform approximation by all ratios in each printed row of width `n + 2`. -/
theorem eulerGompertz_uniform_error (n k : ℕ) (hk : k < n + 2) :
    |(gould n k : ℝ) / bell n k - Integral.delta| ≤ 1 / ((n : ℝ) + 2) := by
  let j := n + 1 - k
  have hj : j ≤ n + 1 := Nat.sub_le _ _
  have he : n + 1 - j = k := by
    dsimp [j]
    omega
  rw [integral_eq_critical, ← he, gould, bell, rows_reflect 1 1 n j hj, rows_reflect 1 2 n j hj]
  exact GouldThreshold.uniform_error n j hj

/-- Every row from printed row 2 has one circular block of each strict sign. -/
theorem eulerGompertz_row_signs (n : ℕ) :
    (∃ i < n + 2, residual Integral.delta n i < 0) ∧
    (∃ j < n + 2, 0 < residual Integral.delta n j) ∧
    ¬ AlternatingFour (n + 2) (residual Integral.delta n) := by
  rw [integral_eq_critical]
  exact critical_signs n

/-- The largest circular alternating sample has two entries in every row. -/
theorem eulerGompertz_exactly_two (n : ℕ) :
    CyclicSamples (n + 2) 1 (residual Integral.delta n) ∧
    ∀ q : ℕ, 2 ≤ q → ¬ CyclicSamples (n + 2) q (residual Integral.delta n) := by
  obtain ⟨hn, hp, h4⟩ := eulerGompertz_row_signs n
  exact exact_two_cyclic_changes hn hp h4

/-- The integral is the unique slope with both signs in every row. -/
theorem eulerGompertz_unique (t : ℝ) :
    (∀ n, (∃ k < n + 2, residual t n k < 0) ∧
      (∃ k < n + 2, 0 < residual t n k)) ↔ t = Integral.delta := by
  constructor
  · intro hp
    by_contra h
    rw [integral_eq_critical] at h
    obtain ⟨n, hs | hs⟩ := off_critical_row t h
    · obtain ⟨k, hk, hneg⟩ := (hp n).1
      exact (not_lt_of_ge (hs k hk).le) hneg
    · obtain ⟨k, hk, hpos⟩ := (hp n).2
      exact (not_lt_of_ge hpos.le) (hs k hk)
  · rintro rfl n
    exact ⟨(eulerGompertz_row_signs n).1, (eulerGompertz_row_signs n).2.1⟩

/-- At the actual integral slope, row 18 attains the upper bound for a horizontal barrier. -/
theorem integral_three_crossings :
    Crosses 18 3 (fun k => residual Integral.delta 16 k - 375) := by
  rw [integral_eq_critical]
  exact Sharp.critical_three_crossings

end KnuthGould
