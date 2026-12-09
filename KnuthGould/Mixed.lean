module

public import KnuthGould.Shape
public import KnuthGould.Ratios

/-! The threshold theorem in the original, left-to-right column numbering. -/

@[expose] public section

namespace KnuthGould

/-- Reflecting columns converts the two implementations of the triangle recurrence. -/
theorem rows_reflect (a b : ℝ) (m k : ℕ) (hk : k ≤ m+1) :
    rows b a m (m+1-k) = GouldThreshold.triangle a b m k := by
  induction m generalizing k with
  | zero =>
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl <;> simp [rows, GouldThreshold.triangle]
  | succ m ih =>
    have step := rows_triangle b a m
    induction k with
    | zero =>
      change rows b a (m+1) (m+2-0) = GouldThreshold.triangle a b m (m+1)
      rw [Nat.sub_zero, step.1]
      simpa using ih (m+1) le_rfl
    | succ k ihk =>
      change rows b a (m+1) (m+2-(k+1)) =
        GouldThreshold.triangle a b (m+1) k + GouldThreshold.triangle a b m k
      rw [step.2 _ (by omega)]
      rw [show m+2-(k+1)+1 = m+2-k by omega, show m+2-(k+1) = m+1-k by omega]
      exact congrArg₂ (·+·) (ihk (by omega)) (ih k (by omega))

theorem bell_pos (n k : ℕ) (hk : k < n+2) : 0 < (bell n k : ℝ) := by
  let j := n+1-k
  have hj : j ≤ n+1 := Nat.sub_le _ _
  have eq : n+1-j = k := by dsimp [j]; omega
  unfold bell
  rw [← eq, rows_reflect 1 2 n j hj]
  exact GouldThreshold.denom_pos _ _

/-- On valid cells the sign is the sign of the ratio's displacement from the threshold. -/
theorem residual_reflect (t : ℝ) (m k : ℕ) (hk : k ≤ m+1) :
    residual t m (m+1-k) = (GouldThreshold.ratio m k - t) * GouldThreshold.B m k := by
  unfold residual gould bell
  rw [rows_reflect 1 1 m k hk, rows_reflect 1 2 m k hk]
  change _ = (GouldThreshold.A m k / GouldThreshold.B m k - _) * _
  rw [sub_mul, div_mul_cancel₀ _ (GouldThreshold.denom_pos _ _).ne']

/-- Every off-critical parameter gives a strict common sign in every sufficiently late row. -/
theorem off_critical_eventually (t : ℝ) (ht : t ≠ GouldThreshold.critical) :
    ∃ N, ∀ m ≥ N, (∀ k < m+2, 0 < residual t m k) ∨ (∀ k < m+2, residual t m k < 0) := by
  obtain ⟨N,hN⟩ := GouldThreshold.eventually_separated ht
  refine ⟨N, fun m hm => ?_⟩
  rcases hN m hm with hp | hn
  · left; intro k hk
    let j := m+1-k
    have hj : j ≤ m+1 := Nat.sub_le _ _
    have eq : m+1-j = k := by dsimp [j]; omega
    rw [← eq, residual_reflect t m j hj]
    exact mul_pos (sub_pos.mpr (hp j hj)) (GouldThreshold.denom_pos _ _)
  · right; intro k hk
    let j := m+1-k
    have hj : j ≤ m+1 := Nat.sub_le _ _
    have eq : m+1-j = k := by dsimp [j]; omega
    rw [← eq, residual_reflect t m j hj]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hn j hj)) (GouldThreshold.denom_pos _ _)

theorem off_critical_row (t : ℝ) (ht : t ≠ GouldThreshold.critical) :
    ∃ n, (∀ k < n+2, 0 < residual t n k) ∨ (∀ k < n+2, residual t n k < 0) := by
  obtain ⟨N,hN⟩ := off_critical_eventually t ht
  exact ⟨N,hN N le_rfl⟩

/-- Both strict signs in every row, together with the exact circular no-four bound. -/
theorem critical_signs (m : ℕ) :
    (∃ i < m+2, residual GouldThreshold.critical m i < 0) ∧
    (∃ j < m+2, 0 < residual GouldThreshold.critical m j) ∧
    ¬ AlternatingFour (m+2) (residual GouldThreshold.critical m) := by
  obtain ⟨⟨i,hi,li⟩,⟨j,hj,gj⟩⟩ := (GouldThreshold.persistent_iff _).2 rfl m
  refine ⟨⟨m+1-i, by omega, ?_⟩, ⟨m+1-j, by omega, ?_⟩,residual_no_alternating_four _ m⟩
  · rw [residual_reflect _ m i hi]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr li) (GouldThreshold.denom_pos _ _)
  · rw [residual_reflect _ m j hj]
    exact mul_pos (sub_pos.mpr gj) (GouldThreshold.denom_pos _ _)

end KnuthGould
