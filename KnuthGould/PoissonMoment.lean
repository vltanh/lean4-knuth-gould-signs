module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Poisson moments give the printed Bell triangle and coefficient bounds for
its generating function. These are denominator estimates for the signed peaks. -/

@[expose] public section
namespace KnuthGould.PoissonMoment
open Real
noncomputable section

def term (p q m : ℕ) : ℝ :=
  ((m:ℝ)+1)^p * (m:ℝ)^q / m.factorial

def moment (p q : ℕ) : ℝ := (∑' m, term p q m) / exp 1

private theorem expSeries (x : ℝ) :
    HasSum (fun m : ℕ => x^m / m.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem summableTerm (p q : ℕ) : Summable (term p q) := by
  let C : ℝ := (p+q).factorial * exp 1
  apply Summable.of_nonneg_of_le (fun m => by dsimp [term]; positivity) _
    ((expSeries (exp 1)).summable.mul_left C)
  intro m
  have hh := Real.pow_div_factorial_le_exp ((m:ℝ)+1) (by positivity) (p+q)
  rw [div_le_iff₀ (by positivity), Real.exp_add, show Real.exp (m:ℝ) = (Real.exp 1)^m by simpa using Real.exp_nat_mul 1 m] at hh
  have hq : (m:ℝ)^q ≤ ((m:ℝ)+1)^q := by gcongr; linarith
  dsimp [term,C]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((m:ℝ)+1)^(p+q) := by rw [pow_add]; gcongr
    _ ≤ _ := by
      convert hh using 1
      ring

theorem moment_step (p q : ℕ) :
    moment (p+1) q = moment p (q+1) + moment p q := by
  unfold moment
  rw [← add_div, ← (summableTerm p (q+1)).tsum_add (summableTerm p q)]
  congr 1
  apply tsum_congr
  intro m
  simp only [term,pow_succ]
  ring

theorem moment_shift (q : ℕ) : moment 0 (q+1) = moment q 0 := by
  unfold moment
  rw [(summableTerm 0 (q+1)).tsum_eq_zero_add]
  simp only [term, pow_zero, one_mul, zero_pow (Nat.succ_ne_zero q),
    Nat.cast_zero, zero_div, zero_add, mul_one]
  congr 1
  apply tsum_congr
  intro m
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem moment_base : moment 0 0 = 1 := by
  have hh := (expSeries 1).tsum_eq
  simpa [moment,term,one_pow, (Real.exp_pos 1).ne'] using
    congrArg (fun t : ℝ => t / exp 1) hh

theorem moment_zero (n : ℕ) : moment 0 n = (∑' m : ℕ, (m:ℝ)^n / m.factorial) / exp 1 := by
  simp [moment,term]

theorem weighted_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    moment 0 n * r^n / n.factorial ≤ exp (exp r - 1) := by
  have hs : Summable (fun m : ℕ => (m:ℝ)^n / m.factorial) := by
    exact (summableTerm 0 n).congr (fun m => by simp [term])
  have hh := (expSeries (exp r)).tsum_eq
  rw [moment_zero, Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos 1)).2
  calc
    _ = (∑' m : ℕ, ((m:ℝ)^n / m.factorial) * (r^n / n.factorial)) := by
      rw [tsum_mul_right]; field_simp
    _ ≤ ∑' m : ℕ, (exp r)^m / m.factorial := by
      apply (hs.mul_right _).tsum_le_tsum _ (expSeries _).summable
      intro m
      have h := Real.pow_div_factorial_le_exp ((m:ℝ)*r) (by positivity) n
      rw [Real.exp_nat_mul, mul_pow] at h
      calc
        _ = ((m:ℝ)^n * r^n / n.factorial) / m.factorial := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := hh

/-- Keeping one term of Dobiński's sum bounds the Bell coefficient below. -/
theorem single_term (n m : ℕ) : (m:ℝ)^n / m.factorial / exp 1 ≤ moment 0 n := by
  rw [moment_zero]
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  have hs : Summable (fun j : ℕ => (j:ℝ)^n / j.factorial) := by
    exact (summableTerm 0 n).congr (fun m => by simp [term])
  exact hs.le_tsum m (fun j _ => by positivity)

end
end KnuthGould.PoissonMoment
