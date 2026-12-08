module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! A central Bell coefficient by one term of Dobiński's sum. The loss in its
logarithm is bounded by a polynomial in the positive saddle radius. -/

@[expose] public section
namespace KnuthGould.PointMass
open Real
noncomputable section

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 ≤ (x+1)*(log (x+1)-log x) := by
  have hp : 0 < x+1 := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne', inv_div] at hh
  calc
    (1:ℝ) = (x+1)*(1-x/(x+1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hp.le

/-- Elementary upper bound with only logarithmic loss in Stirling's scale. -/
theorem log_factorial {n : ℕ} (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ ((n:ℝ)+1)*log n - n + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : 0 < ((k+1 : ℕ):ℝ) := by positivity
    have hh := log_step hk
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    specialize ih (by omega)
    push_cast at *
    linarith

/-- At n=r exp r, keeping m=floor(exp r) makes the loss at most
3r+log n+3 in the log of the normalized coefficient. -/
theorem central {B r : ℝ} {n : ℕ} (hr : 1 ≤ r) (hn : (n:ℝ) = r * exp r)
    (hsingle : ∀ m : ℕ, (m:ℝ)^n / m.factorial / exp 1 ≤ B) :
    exp r-1 - (3*r + log n + 3) ≤ log (B*r^n/n.factorial) := by
  let m := ⌊exp r⌋₊
  have hrp : 0 < r := by linarith
  have her : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  have hm0 : (m:ℝ) ≤ exp r := Nat.floor_le (exp_pos _).le
  have hm1 : exp r < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmp : 0 < (m:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := hn ▸ mul_pos hrp (exp_pos r)
  have hf (j : ℕ) : 0 < (j.factorial : ℝ) := by positivity
  have hlm : log (m:ℝ) ≤ r := by simpa using Real.log_le_log hmp hm0
  have hln : log (n:ℝ) = log r + r := by rw [hn, Real.log_mul hrp.ne' (exp_pos _).ne', Real.log_exp]
  have hg := Real.one_sub_inv_le_log_of_pos (div_pos hmp (exp_pos r))
  rw [Real.log_div hmp.ne' (exp_pos _).ne', Real.log_exp, inv_div] at hg
  have hdeficit : -(2*r) ≤ (n:ℝ)*(log m-r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hg hnp.le)
    rw [hn]
    field_simp
    have hmhalf : exp r ≤ 2*(m:ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left (show exp r-(m:ℝ) ≤ 1 by linarith) (exp_pos r).le
    nlinarith [mul_nonneg hrp.le (sub_nonneg.mpr hmhalf),
      mul_nonneg hrp.le (sub_nonneg.mpr h1)]
  have hnml : (m:ℝ)*log m ≤ n := by
    calc
      _ ≤ (m:ℝ)*r := mul_le_mul_of_nonneg_left hlm hmp.le
      _ ≤ _ := by rw [hn,mul_comm r]; exact mul_le_mul_of_nonneg_right hm0 hrp.le
  have hfn := log_factorial (n := n) (by exact_mod_cast hnp)
  have hfm := log_factorial (n := m) (by exact_mod_cast hmp)
  have hlb := Real.log_le_log (show 0 < (m:ℝ)^n/m.factorial/exp 1 by positivity) (hsingle m)
  rw [Real.log_div (by positivity) (exp_pos _).ne', Real.log_exp,
    Real.log_div (by positivity) (hf _).ne', Real.log_pow] at hlb
  have hB : 0 < B := lt_of_lt_of_le (by positivity) (hsingle m)
  rw [Real.log_div (by positivity) (hf _).ne', Real.log_mul hB.ne' (by positivity), Real.log_pow]
  nlinarith [congrArg (fun t : ℝ => (n:ℝ)*t) hln]

end
end KnuthGould.PointMass
