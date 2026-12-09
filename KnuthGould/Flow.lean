module

public import KnuthGould.Shape
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The jet of a solution of `f' = 1 + exp(x) f` obeys a positive finite-dimensional
differential system. Columns in this module run from right to left. -/

@[expose] public section

namespace KnuthGould.Flow

open Real Finset
noncomputable section

def slope (f : ℝ → ℝ) (x : ℝ) := 1 + exp x * f x

def jet (f : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, j, x => exp x * slope f x + (if j = 0 then 0 else exp x * f x)
  | n + 1, j, x => exp x * jet f n (n+1) x + ∑ i ∈ range j, jet f n i x

theorem jet_right (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    jet f (n+1) 0 x = exp x * jet f n (n+1) x := by simp [jet]

theorem jet_step (f : ℝ → ℝ) (n j : ℕ) (x : ℝ) :
    jet f (n+1) (j+1) x = jet f (n+1) j x + jet f n j x := by
  simp only [jet, sum_range_succ]; ring

theorem slope_derivative {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (slope f x) x) (x : ℝ) :
    HasDerivAt (slope f) (jet f 0 1 x) x := by
  convert ((Real.hasDerivAt_exp x).mul (hf x)).const_add 1 using 1 <;> first | rfl | (simp [slope, jet]; ring)

theorem jet_derivative {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (slope f x) x)
    (n j : ℕ) (hj : j ≤ n+1) (x : ℝ) :
    HasDerivAt (jet f n j) (jet f (n+1) (j+1) x) x := by
  induction n generalizing j with
  | zero =>
    have h := (Real.hasDerivAt_exp x).mul (slope_derivative hf x)
    have e := (Real.hasDerivAt_exp x).mul (hf x)
    have cj : j = 0 ∨ j = 1 := by omega
    rcases cj with rfl | rfl
    · convert h using 1 <;> first | rfl | (ext y; simp [jet, slope]) | (simp [jet, slope]; ring)
    · convert h.add e using 1 <;> first | rfl | (simp [jet, slope, sum_range_succ]; ring)
  | succ n ih =>
    induction j with
    | zero =>
      have h := (Real.hasDerivAt_exp x).mul (ih (n+1) (by omega))
      simp_rw [show jet f (n+1) 0 = fun y => exp y * jet f n (n+1) y from funext (jet_right f n)]
      rw [jet_step, jet_right, jet_right]
      convert h using 1; ring
    | succ j ij =>
      have a := ij (by omega)
      have b := ih j (by omega)
      rw [show jet f (n+1) (j+1) = fun y => jet f (n+1) j y + jet f n j y from
        funext (jet_step f n j), jet_step f (n+1) (j+1)]
      exact a.add b

/-- The scalar derivative tower has the first column of each jet row as its tail. -/
def tower (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | 1 => slope f
  | n+2 => jet f n (n+1)

theorem tower_derivative {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (slope f x) x)
    (j : ℕ) (x : ℝ) : HasDerivAt (tower f j) (tower f (j+1) x) x := by
  match j with
  | 0 => exact hf x
  | 1 => exact slope_derivative hf x
  | n+2 => exact jet_derivative hf n (n+1) (le_refl _) x

theorem jet_at_zero {f : ℝ → ℝ} {t : ℝ} (h : f 0 = -t)
    (n j : ℕ) (hj : j ≤ n+1) :
    jet f n j 0 = residual t n (n+1-j) := by
  induction n generalizing j with
  | zero =>
    have cj : j = 0 ∨ j = 1 := by omega
    rcases cj with rfl | rfl <;> simp [jet, slope, h, residual, gould, bell, rows] <;> ring
  | succ n ih =>
    have st := residual_triangle t n
    induction j with
    | zero =>
      simpa [jet_right, Real.exp_zero] using (ih (n+1) (le_refl _)).trans
        (by simpa using st.1.symm : residual t n (n+1-(n+1)) = residual t (n+1) (n+2))
    | succ j ij =>
      rw [jet_step, ij (by omega), ih j (by omega)]
      rw [st.2 (n+1+1-(j+1)) (by omega)]
      rw [show n+1+1-(j+1)+1 = n+1+1-j by omega, show n+1+1-(j+1) = n+1-j by omega]

end
end KnuthGould.Flow
