module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-! # One-sided growth of derivatives on the positive half-line

A positive lower bound on a positive-order derivative on a tail forces its
primitive past every fixed height. Iterating down the derivative chain rules
this out for a bounded function. Only nonnegative arguments are used. -/

@[expose] public section

namespace KnuthGould

private theorem primitive_eventually_above {g g' : ℝ → ℝ}
    (der : ∀ x ≥ 0, HasDerivAt g (g' x) x)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (lower : ∀ x ≥ a, c ≤ g' x) (B : ℝ) :
    ∃ b ≥ 0, ∀ x ≥ b, B ≤ g x := by
  let b := max (a+1) (a+(B-g a)/c)
  have hb₁ : a+1 ≤ b := le_max_left _ _
  have hb₂ : a+(B-g a)/c ≤ b := le_max_right _ _
  refine ⟨b, by linarith, ?_⟩
  intro x hx
  have hax : a < x := by linarith
  obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope g g' hax
    (fun y hy => (der y (ha.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => der y (ha.trans hy.1.le))
  have hslope : c ≤ (g x-g a)/(x-a) := eq ▸ lower z hz.1.le
  have hsec := (le_div_iff₀ (sub_pos.mpr hax)).mp hslope
  have hdiv : (B-g a)/c ≤ x-a := by linarith
  have hp := (div_le_iff₀ hc).mp hdiv
  linarith [mul_comm c (x-a)]

/-- Any positive-order derivative of a bounded function must come below any
positive signed threshold arbitrarily far out. The sign multiplier is arbitrary. -/
theorem bounded_no_positive_derivative_tail (f : Nat → ℝ → ℝ)
    (der : ∀ k x, 0 ≤ x → HasDerivAt (f k) (f (k+1) x) x)
    {M : ℝ} (bounded : ∀ x ≥ 0, |f 0 x| ≤ M)
    (k : Nat) (s : ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∃ x ≥ a, s * f (k+1) x < c := by
  have impossible (j : Nat) (C : ℝ) (hC : 0 < C) (A : ℝ) (hA : 0 ≤ A) :
      ¬ ∀ x ≥ A, C ≤ s * f (j+1) x := by
    induction j generalizing C A with
    | zero =>
      intro h
      obtain ⟨b,hb,ht⟩ := primitive_eventually_above
        (g := fun x => s * f 0 x) (g' := fun x => s * f 1 x)
        (fun x hx => (der 0 x hx).const_mul s) hA hC h (|s| * M+1)
      have top : s * f 0 b ≤ |s| * M := calc
        _ ≤ |s * f 0 b| := le_abs_self _
        _ = |s| * |f 0 b| := abs_mul _ _
        _ ≤ |s| * M := mul_le_mul_of_nonneg_left (bounded b hb) (abs_nonneg s)
      linarith [ht b le_rfl]
    | succ j ih =>
      intro h
      obtain ⟨b,hb,ht⟩ := primitive_eventually_above
        (g := fun x => s * f (j+1) x) (g' := fun x => s * f (j+1+1) x)
        (fun x hx => (der (j+1) x hx).const_mul s) hA hC h 1
      exact ih 1 zero_lt_one b hb ht
  by_contra! h
  exact impossible k c hc (max 0 a) (le_max_left _ _)
    (fun x hx => h x ((le_max_right _ _).trans hx))

end KnuthGould
