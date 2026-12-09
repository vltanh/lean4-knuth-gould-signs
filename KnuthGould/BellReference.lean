module

public import KnuthGould.Shape
public import KnuthGould.PoissonMoment

/-! Dobiński's formula for the Bell denominators in the printed recurrence. -/
@[expose] public section

namespace KnuthGould.BellReference
open Real PoissonMoment
noncomputable section

theorem row_moment (n j : ℕ) (hj : j ≤ n+1) :
    (bell n (n+1-j) : ℝ) = moment j (n+1-j) := by
  induction n generalizing j with
  | zero =>
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simp [bell,rows,moment_shift,moment_base]
    · norm_num [bell,rows,moment_step,moment_shift,moment_base]
  | succ n ih =>
    induction j with
    | zero =>
      simpa [bell, moment_shift] using
        ((rows_triangle (2:ℝ) 1 n).1.trans (by simpa [bell] using ih (n+1) (by omega)))
    | succ j hjind =>
      have hprec := hjind (by omega)
      have hold := ih j (by omega)
      have hstep := (rows_triangle (2:ℝ) 1 n).2 (n+1-j) (by omega)
      have hj1 : n+1+1-(j+1) = n+1-j := by omega
      have hj2 : n+1-j+1 = n+1+1-j := by omega
      change bell (n+1) (n+1-j) = bell (n+1) (n+1-j+1) + bell n (n+1-j) at hstep
      rw [hj2] at hstep
      rw [hj1,hstep,hprec,hold,moment_step,hj2]

theorem scalar_moment (n : ℕ) : scalar n = moment 0 n := by
    match n with
    | 0 => exact moment_base.symm
    | 1 => simpa [scalar,moment_base] using (moment_shift 0).symm
    | n+2 =>
      rw [moment_shift]
      simpa [scalar] using row_moment n (n+1) (by omega)

/-- Dobiński's formula for the first column of the printed Bell triangle. -/
theorem dobinski (n : ℕ) : scalar n = (∑' m : ℕ, (m:ℝ)^n / m.factorial) / exp 1 :=
  (scalar_moment n).trans (moment_zero n)

theorem scalar_pos (n : ℕ) : 0 < scalar n := by
  rw [scalar_moment]
  have hh := PoissonMoment.single_term n 1
  exact lt_of_lt_of_le (by positivity) hh

theorem weighted_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    scalar n * r^n / n.factorial ≤ exp (exp r - 1) := by
  rw [scalar_moment]
  exact PoissonMoment.weighted_le n hr

end
end KnuthGould.BellReference
