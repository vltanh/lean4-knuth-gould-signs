module

public import KnuthGould.Gaussian
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace KnuthGould.LocalModel

open Complex Real Set

noncomputable section

def orbit (s : ℂ) (u : ℝ) := s * Complex.exp (I * u)
def remainder (s : ℂ) (n u : ℝ) :=
  Complex.exp (orbit s u) - Complex.exp s - (I*n)*u + (n*(1+s)/2) * (u : ℂ)^2
private def remainder₁ (s : ℂ) (n u : ℝ) :=
  I * orbit s u * Complex.exp (orbit s u) - I*n + (n*(1+s))*u
private def remainder₂ (s : ℂ) (n u : ℝ) :=
  -(orbit s u + (orbit s u)^2) * Complex.exp (orbit s u) + n*(1+s)
def remainder₃ (s : ℂ) (u : ℝ) :=
  -I * orbit s u * (1 + 3*orbit s u + (orbit s u)^2) * Complex.exp (orbit s u)

private theorem real_der (u : ℝ) : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := by
  simpa using! (hasDerivAt_id u).ofReal_comp

private theorem orbit_der (s : ℂ) (u : ℝ) : HasDerivAt (orbit s) (I * orbit s u) u := by
  convert! ((((real_der u).const_mul I).cexp).const_mul s) using 1
  first | rfl | (simp [orbit]; ring)

private theorem remainder_der (s : ℂ) (n u : ℝ) :
    HasDerivAt (remainder s n) (remainder₁ s n u) u := by
  have d := real_der u
  have h := ((((orbit_der s u).cexp.sub_const (Complex.exp s)).sub (d.const_mul (I*n))).add
    ((d.pow 2).const_mul (n*(1+s)/2)))
  convert! h using 1
  first | rfl | (simp [remainder₁]; ring)

private theorem first_der (s : ℂ) (n u : ℝ) :
    HasDerivAt (remainder₁ s n) (remainder₂ s n u) u := by
  have d := orbit_der s u
  have h := ((((d.const_mul I).mul d.cexp).sub_const (I*n)).add
    ((real_der u).const_mul (n*(1+s))))
  convert! h using 1
  first | rfl | (unfold remainder₂; ring_nf; simp [Complex.I_sq]; ring)

private theorem second_der (s : ℂ) (n u : ℝ) :
    HasDerivAt (remainder₂ s n) (remainder₃ s u) u := by
  have d := orbit_der s u
  have h := ((((d.add (d.pow 2)).neg).mul d.cexp).add_const (n*(1+s)))
  convert! h using 1
  first | rfl | (simp [remainder₃]; ring)

theorem third_bound {s : ℂ} {n u : ℝ} (hs : s * Complex.exp s = n) (hn : 0 ≤ n)
    (hr : 1 ≤ ‖s‖) (hw : ‖s‖*|u| ≤ 1) :
    ‖remainder₃ s u‖ ≤ (5 * Real.exp 1 * n) * ‖s‖^2 := by
  let z := orbit s u
  have hz : ‖z‖ = ‖s‖ := by simp [z, orbit]
  have hdiff : ‖z-s‖ ≤ 1 := by
    dsimp [z, orbit]
    rw [← mul_sub_one, norm_mul]
    exact (mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
      (Real.norm_eq_abs u)) (norm_nonneg _)).trans hw
  have hre : z.re ≤ 1 + s.re := by linarith [Complex.re_le_norm (z-s), Complex.sub_re z s]
  have hexp : ‖Complex.exp z‖ ≤ Real.exp 1 * Real.exp s.re := by
    rw [Complex.norm_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hre
  have hsEq := congrArg norm hs
  simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at hsEq
  have hp : ‖(1 : ℂ) + 3*z + z^2‖ ≤ 5*‖s‖^2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖3*z‖ + ‖z^2‖ := norm_add₃_le
      _ = 1 + 3*‖s‖ + ‖s‖^2 := by simp [hz, norm_pow]
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg s)]
  change ‖-I*z*(1+3*z+z^2)*Complex.exp z‖ ≤ _
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, hz]
  calc
    _ ≤ ‖s‖*(5*‖s‖^2)*(Real.exp 1 * Real.exp s.re) := by gcongr
    _ = _ := by rw [← hsEq]; ring

/-- The normalized angular saddle exponent has a cubic Taylor remainder on every
window with `|s|L ≤ 1`, with a universal numerical constant. -/
theorem angular_remainder {s : ℂ} {n L u : ℝ} (hs : s * Complex.exp s = n) (hn : 0 ≤ n)
    (hr : 1 ≤ ‖s‖) (hw : ‖s‖*L ≤ 1) (hu : u ∈ Icc (-L) L) :
    ‖remainder s n u‖ ≤ (5 * Real.exp 1 * n * ‖s‖^2)*|u|^3 := by
  have a : remainder₁ s n 0 = 0 := by simp [remainder₁, orbit, ← hs]; ring
  have b : remainder₂ s n 0 = 0 := by simp [remainder₂, orbit, ← hs]; ring
  apply Gaussian.cubic_taylor_bound (by positivity) (by simp [remainder, orbit]) a b
    (remainder_der s n) (first_der s n) (second_der s n) _ hu
  intro v hv
  exact third_bound hs hn hr ((mul_le_mul_of_nonneg_left (abs_le.mpr hv) (norm_nonneg s)).trans hw)

/-- The same cubic estimate gives a Gaussian decay bound outside the
integration window as far as a fixed multiple of the reciprocal radius. -/
theorem inner_gap {s : ℂ} {n u : ℝ} (hs : s*Complex.exp s = n) (hn : 0 ≤ n)
    (hr : 1 ≤ ‖s‖) (hq : ‖s‖ ≤ 2*(1+s.re)) (hu : 40 * Real.exp 1 * (‖s‖*|u|) ≤ 1) :
    (Complex.exp (orbit s u) - Complex.exp s - (I*n)*u).re ≤ -n*‖s‖*u^2/8 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hconst : 0 ≤ 40*Real.exp 1-1 := by linarith
  have huv : ‖s‖*|u| ≤ 1 := by
    nlinarith [mul_nonneg hconst (mul_nonneg (norm_nonneg s) (abs_nonneg u))]
  have h := angular_remainder (L := |u|) hs hn hr huv (abs_le.mp (le_refl |u|))
  have hp := mul_le_mul_of_nonneg_left hu (show 0 ≤ n*‖s‖*u^2 by positivity)
  have ha : |u|^3 = |u| * u^2 := by rw [pow_succ, sq_abs]; ring
  rw [ha] at h
  have hrp := (Complex.re_le_norm _).trans h
  have eqn : (remainder s n u).re =
      (Complex.exp (orbit s u) - Complex.exp s - (I*n)*u).re + (n*(1+s.re)/2)*u^2 := by
    unfold remainder
    simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  rw [eqn] at hrp
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hn (sq_nonneg u))]

/-- On an explicit shrinking angular window, the Gaussian approximates the
actual local saddle integrand with a uniform relative-scale error. -/
theorem saddle_window {s : ℂ} {n L : ℝ} (hs : s*Complex.exp s = n) (hn : 0 < n)
    (hr : 1 ≤ ‖s‖) (hL : 0 ≤ L) (hw : ‖s‖*L ≤ 1) (hq : ‖s‖ ≤ 2*(1+s.re))
    (hsmall : (5 * Real.exp 1 * n * ‖s‖^2)*L^3 ≤ 1) :
    ‖(∫ u in -L..L, Complex.exp (Complex.exp (orbit s u) - Complex.exp s - (I*n)*u)) -
      ∫ u in -L..L, Complex.exp (-(n*(1+s)/2) * (u:ℂ)^2)‖ / (1 / √(n*‖s‖)) ≤
        (160 * Real.exp 1) * √(‖s‖/n) := by
  let q := fun u : ℝ => -(n*(1+s)/2) * (u:ℂ)^2
  have qr (u : ℝ) : (q u).re = -(n*(1+s.re)/2)*u^2 := by
    simp [q, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  have he := Gaussian.exponential_window_error (c := 1/4) (C := 5 * Real.exp 1) (n := n)
    (r := ‖s‖) (L := L) (q := q) (e := remainder s n) (by norm_num) (by positivity)
    hn (by linarith) hL (by unfold q; fun_prop)
    (by unfold remainder orbit; fun_prop)
    (fun u _ => by
      rw [qr]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hn.le (sq_nonneg u))])
    (fun u hu => (angular_remainder hs hn.le hr hw hu).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 3) (by positivity)).trans hsmall))
    (fun u hu => angular_remainder hs hn.le hr hw hu)
  have hsum (u : ℝ) : q u + remainder s n u =
      Complex.exp (orbit s u) - Complex.exp s - (I*n)*u := by unfold q remainder; ring
  simp_rw [hsum] at he
  apply Gaussian.relative_scale hn (by linarith)
  convert he using 1
  field_simp [hn.ne']; ring

end
end KnuthGould.LocalModel
