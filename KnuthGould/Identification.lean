module

public import KnuthGould.Flow
public import KnuthGould.Integral
public import KnuthGould.Positive
public import KnuthGould.Growth
public import KnuthGould.Mixed

/-! Identification of the critical slope with the Euler–Gompertz integral. -/

@[expose] public section

namespace KnuthGould

open Flow Finset
noncomputable section

private theorem no_strict_row (n : ℕ) (s : ℝ) :
    ¬ ∀ k < n+2, 0 < s * residual Integral.delta n k := by
  intro h
  let f := Integral.solution
  have hf (x : ℝ) : HasDerivAt f (slope f x) x := Integral.solution_deriv x
  let v := fun (i : Fin (n+2)) (x : ℝ) => s * jet f n i x
  have hd (i : Fin (n+2)) (x : ℝ) :
      HasDerivAt (v i) (s * jet f (n+1) (i.val+1) x) x :=
    (jet_derivative hf n i (by omega) x).const_mul s
  have h0 (i : Fin (n+2)) : 0 < v i 0 := by
    change 0 < s * jet f n i 0
    rw [jet_at_zero Integral.solution_zero n _ (by omega)]
    exact h _ (by omega)
  have hs := positive_orthant_persistence v
    (fun i x => (hd i x).differentiableAt) h0 (by
      intro x _ hp i
      rw [(hd i x).deriv]
      simp only [jet, mul_add, Finset.mul_sum]
      apply add_nonneg
      · rw [← mul_assoc, mul_comm s, mul_assoc]
        exact mul_nonneg (Real.exp_pos _).le (hp ⟨n+1,by omega⟩).le
      · apply Finset.sum_nonneg
        intro j hj
        exact (hp ⟨j,by have := Finset.mem_range.mp hj; omega⟩).le)
  let last : Fin (n+2) := ⟨n+1,by omega⟩
  obtain ⟨x,hx,hbad⟩ := bounded_no_positive_derivative_tail (tower f)
    (fun k x _ => tower_derivative hf k x) Integral.solution_bounded
    (n+1) s (h0 last) 0
  exact (not_lt_of_ge (hs x hx last)) hbad

theorem integral_eq_critical : Integral.delta = GouldThreshold.critical := by
  by_contra he
  obtain ⟨n,h | h⟩ := off_critical_row _ he
  · exact no_strict_row n 1 (fun k hk => by simpa using h k hk)
  · exact no_strict_row n (-1) (fun k hk => by simpa using h k hk)

end
end KnuthGould
