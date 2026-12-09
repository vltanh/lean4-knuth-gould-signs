module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Positive and negative coefficient masses of a real exponential generating
function. The real value controls cancellation, while a nonreal value detects
the magnitude left after cancellation. -/

@[expose] public section

namespace KnuthGould.SignedMass
open Filter
noncomputable section

/-- The signed coefficients are first divided by their factorials. -/
def coeff (u : ℕ → ℝ) (n : ℕ) : ℝ := u n / n.factorial

def mass (u : ℕ → ℝ) (s r : ℝ) : ℝ :=
  ∑' n : ℕ, max (s * coeff u n) 0 * r ^ n

/-- The power series here has real Taylor coefficients. -/
def Represents (u : ℕ → ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ z, HasSum (fun n : ℕ => (coeff u n : ℂ) * z ^ n) (F z)

private theorem sum_abs {u : ℕ → ℝ} {F : ℂ → ℂ} (h : Represents u F)
    (r : ℝ) (hr : 0 ≤ r) : Summable (fun n : ℕ => |coeff u n| * r ^ n) := by
  have hh : HasSum (fun n : ℕ => coeff u n * r ^ n) (F (r : ℂ)).re := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.hasSum_re (h (r : ℂ))
  simpa only [abs_mul, abs_pow, abs_of_nonneg hr] using hh.summable.abs

theorem summable_mass {u : ℕ → ℝ} {F : ℂ → ℂ} (h : Represents u F)
    {s r : ℝ} (hs : |s| = 1) (hr : 0 ≤ r) :
    Summable (fun n : ℕ => max (s * coeff u n) 0 * r ^ n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (le_max_right _ _) (pow_nonneg hr n))
    _ (sum_abs h r hr)
  intro n
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr n)
  exact max_le (by simpa [abs_mul, hs] using le_abs_self (s * coeff u n)) (abs_nonneg _)

/-- One angular sample and one real sample give a lower bound for *each* sign. -/
theorem two_mass_ge {u : ℕ → ℝ} {F : ℂ → ℂ} (h : Represents u F)
    (s : ℝ) (hs : |s| = 1) (z : ℂ) :
    ‖F z‖ + s * (F (‖z‖ : ℝ)).re ≤ 2 * mass u s ‖z‖ := by
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hnorm : ‖F z‖ ≤ ∑' n : ℕ, |coeff u n| * r ^ n := by
    rw [← (h z).tsum_eq]
    have hn : Summable (fun n : ℕ => ‖(coeff u n : ℂ) * z^n‖) := by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using sum_abs h r hr
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
  have hreal : HasSum (fun n : ℕ => coeff u n * r ^ n) (F (r : ℂ)).re := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.hasSum_re (h (r : ℂ))
  have htotal := ((sum_abs h r hr).hasSum.add (hreal.mul_left s))
  have heq : HasSum (fun n : ℕ => 2 * (max (s * coeff u n) 0 * r^n))
      ((∑' n, |coeff u n| * r ^ n) + s * (F (r : ℂ)).re) := by
    apply htotal.congr_fun
    intro n
    have ha : |s * coeff u n| = |coeff u n| := by rw [abs_mul, hs, one_mul]
    by_cases hp : 0 ≤ s * coeff u n
    · rw [abs_of_nonneg hp] at ha
      rw [max_eq_left hp, ← ha]; ring
    · rw [max_eq_right (le_of_not_ge hp)]
      rw [abs_of_neg (lt_of_not_ge hp)] at ha
      rw [← ha]; ring
  have hv := heq.unique ((summable_mass h hs hr).hasSum.mul_left 2)
  change ‖F z‖ + s * (F (r : ℂ)).re ≤ 2 * mass u s r
  calc
    _ ≤ (∑' n, |coeff u n| * r ^ n) + s * (F (r : ℂ)).re := by linarith
    _ = _ := hv

def lifted (x : ℝ) : ℂ := (x : ℂ) + (2 * Real.pi : ℝ) * Complex.I

theorem lifted_radius_le (x : ℝ) (hx : 0 ≤ x) : ‖lifted x‖ ≤ x + 2 * Real.pi := by
  simpa [lifted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    abs_of_pos Real.pi_pos] using
    norm_add_le (x : ℂ) ((2 * Real.pi : ℝ) * Complex.I)

/-- A double exponential on the adjacent sheet forces a large mass on both sides. -/
theorem mass_lower {u : ℕ → ℝ} {F : ℂ → ℂ} (h : Represents u F)
    (hb : ∀ r : ℝ, 0 ≤ r → |(F r).re| ≤ 1)
    (hj : ∀ x : ℝ, (F (lifted x)).im = 2 * Real.pi * Real.exp (Real.exp x))
    {s x : ℝ} (hs : |s| = 1) :
    Real.exp (Real.exp x) ≤ mass u s ‖lifted x‖ := by
  have h₁ := two_mass_ge h s hs (lifted x)
  have h₂ := (Complex.abs_im_le_norm (F (lifted x)))
  have h₃ := hb _ (norm_nonneg (lifted x))
  have hh : |s * (F (‖lifted x‖ : ℝ)).re| ≤ 1 := by simpa [abs_mul, hs] using h₃
  have hh' := (abs_le.mp hh).1
  rw [hj, abs_of_nonneg (by positivity)] at h₂
  have he := Real.one_le_exp (Real.exp_pos x).le
  nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi - 3 by linarith [Real.two_le_pi])
    (Real.exp_pos (Real.exp x)).le]

/-- A uniform bound on powered coefficients would force single-exponential
growth in a fixed power of the radius. -/
private theorem mass_upper {u : ℕ → ℝ} {F : ℂ → ℂ} (h : Represents u F)
    {s r A K : ℝ} (hs : |s| = 1) (hr : 0 ≤ r) (hA : 1 ≤ A) (hK : 1 ≤ K)
    {k : ℕ} (hk : k ≠ 0)
    (hc : ∀ n : ℕ, (max (s * coeff u n) 0)^k * n.factorial ≤ A * K^n) :
    mass u s r ≤ 2 * A * Real.exp (K * (2*r)^k) := by
  let E := Real.exp (K * (2*r)^k)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
  have hAE : 1 ≤ A * E := one_le_mul_of_one_le_of_one_le hA hE
  have hpoint (n : ℕ) : max (s * coeff u n) 0 * r ^ n ≤ (A * E) * (1 / 2 : ℝ)^n := by
    let m := max (s * coeff u n) 0
    have hm : 0 ≤ m := le_max_right _ _
    have hf : 0 < (n.factorial : ℝ) := by positivity
    have hc' : m^k ≤ A * K^n / n.factorial := (le_div_iff₀ hf).2 (hc n)
    have hd : (m * (2*r)^n)^k ≤ A * E := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      calc
        _ ≤ (A * K^n / n.factorial) * ((2*r)^k)^n := by gcongr
        _ = A * ((K * (2*r)^k)^n / n.factorial) := by rw [mul_pow]; ring
        _ ≤ A * E := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Real.pow_div_factorial_le_exp (K * (2*r)^k) (by positivity) n
    have hd' : m * (2*r)^n ≤ A * E := by
      rcases le_total (m * (2*r)^n) 1 with hl | hl
      · exact hl.trans hAE
      · exact (le_self_pow₀ hl hk).trans hd
    calc
      _ = (m * (2*r)^n) * (1/2:ℝ)^n := by dsimp [m]; rw [mul_assoc, ← mul_pow]; ring_nf
      _ ≤ _ := by gcongr
  change (∑' n, _) ≤ _
  calc
    _ ≤ ∑' n : ℕ, (A*E) * (1/2 : ℝ)^n :=
      (summable_mass h hs hr).tsum_le_tsum hpoint (summable_geometric_two.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; dsimp [E]; ring

/-- Each sign exceeds every fixed Gevrey bound of order strictly below one.
The factorial-power formulation avoids real exponents. -/
theorem excursions {u : ℕ → ℝ} {F : ℂ → ℂ} (h : Represents u F)
    {s : ℝ} (hs : |s| = 1) (hl : ∀ x : ℝ, Real.exp (Real.exp x) ≤ mass u s ‖lifted x‖)
    (k : ℕ) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K) (N : ℕ) :
    ∃ n ≥ N, K^n < (max (s * coeff u n) 0)^k * n.factorial := by
  by_contra! hcontra
  let c (n : ℕ) := (max (s * coeff u n) 0)^k * (n.factorial : ℝ)
  have hc0 (n : ℕ) : 0 ≤ c n := mul_nonneg (pow_nonneg (le_max_right _ _) _) (by positivity)
  let A := 1 + ∑ i ∈ Finset.range N, c i
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hc0 i))
  have hc (n : ℕ) : c n ≤ A * K^n := by
    by_cases hn : n < N
    · have hh := Finset.single_le_sum (f := c) (fun i _ => hc0 i) (Finset.mem_range.mpr hn)
      exact le_trans (by dsimp [A]; linarith : c n ≤ A)
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hK))
    · exact (hcontra n (by omega)).trans (le_mul_of_one_le_left (by positivity) hA)
  let D := |Real.log (2*A)| + K * 4^k + 1
  obtain ⟨x, hx⟩ := exists_gt (max (max (2*Real.pi) 1) (D * (k+1).factorial))
  have hxp : 1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx.le)
  have hpi : 2*Real.pi ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx.le)
  have hf : 0 < ((k+1).factorial : ℝ) := by positivity
  have hd : D < x / (k+1).factorial := (lt_div_iff₀ hf).2 ((le_max_right _ _).trans_lt hx)
  have hxk : 1 ≤ x^k := one_le_pow₀ hxp
  have hp : D * x^k < Real.exp x := by
    calc
      _ < (x / (k+1).factorial) * x^k := mul_lt_mul_of_pos_right hd (by linarith)
      _ = x^(k+1) / (k+1).factorial := by rw [pow_succ]; ring
      _ ≤ _ := Real.pow_div_factorial_le_exp x (by linarith) (k+1)
  have hlog : Real.log (2*A) + K * (4*x)^k < Real.exp x := by
    rw [mul_pow]; dsimp [D] at hp
    nlinarith [le_abs_self (Real.log (2*A)),
      mul_nonneg (abs_nonneg (Real.log (2*A))) (sub_nonneg.mpr hxk)]
  have hupper := mass_upper h hs (norm_nonneg (lifted x)) hA hK hk hc
  have hr : 2*‖lifted x‖ ≤ 4*x := by linarith [lifted_radius_le x (by linarith)]
  have hcomp : K*(2*‖lifted x‖)^k ≤ K*(4*x)^k := by gcongr
  have hbig : Real.exp (Real.exp x) ≤ 2*A * Real.exp (K*(4*x)^k) :=
    (hl x).trans (hupper.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomp) (by linarith)))
  rw [← Real.exp_log (show 0 < 2*A by linarith), ← Real.exp_add] at hbig
  exact (not_lt_of_ge (Real.exp_le_exp.mp hbig)) hlog

/-- Radius of a point exactly one period above the real axis. -/
theorem lifted_sq (x : ℝ) : ‖lifted x‖^2 = x^2 + (2*Real.pi)^2 := by
  rw [Complex.sq_norm]
  simp [lifted, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring

/-- A finite-radius lower bound with the leading constant of the logarithmic
amplitude penalty. The normalization is the logarithm of the Bell EGF. -/
theorem bell_mass_lower {u : ℕ → ℝ} {s x : ℝ} (hx : 0 < x)
    (hl : Real.exp (Real.exp x) ≤ mass u s ‖lifted x‖) :
    let r := ‖lifted x‖;
    -(2 * Real.pi^2) - (2 * Real.pi^4) / x^2 ≤
      r / Real.exp r * (Real.log (mass u s r) - (Real.exp r - 1)) := by
  let r := ‖lifted x‖
  change _ ≤ r / Real.exp r * _
  have hr : 0 ≤ r := norm_nonneg _
  have hr2 : r^2 = x^2 + (2*Real.pi)^2 := lifted_sq x
  have hxr : x ≤ r := by nlinarith [sq_nonneg (2*Real.pi)]
  have hdiff : r-x ≤ (2*Real.pi)^2 / (2*x) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (r-x)]
  have hd2 := pow_le_pow_left₀ (sub_nonneg.mpr hxr) hdiff 2
  have hgeom : r*(r-x) ≤ 2*Real.pi^2 + 2*Real.pi^4/x^2 := by
    field_simp [hx.ne'] at hd2 ⊢
    nlinarith [congrArg (fun t : ℝ => x^2*t) hr2]
  have hlog : Real.exp x ≤ Real.log (mass u s r) := by
    simpa using Real.log_le_log (Real.exp_pos _) hl
  have he := Real.add_one_le_exp (x-r)
  rw [Real.exp_sub] at he
  have he' := (le_div_iff₀ (Real.exp_pos r)).mp he
  have hmain : -(r*(r-x)) ≤ r / Real.exp r *
      (Real.log (mass u s r) - (Real.exp r - 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos r)]
    nlinarith [mul_nonneg hr (show 0 ≤ Real.exp x - (x-r+1)*Real.exp r by linarith),
      mul_nonneg hr (sub_nonneg.mpr hlog)]
  linarith

end
end KnuthGould.SignedMass
