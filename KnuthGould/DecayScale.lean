module

public import KnuthGould.ArcLoss
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Rates of the discarded-arc and Gaussian errors

For the window L = r/√x the loss is at least r². Multiplying the normalized
error by log x still leaves a quantity tending to zero. -/

@[expose] public section
namespace KnuthGould.DecayScale
open Real Filter
open scoped Topology
noncomputable section

private theorem exp_one_bound : exp 1 ≤ 4 := by
  have hh := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  norm_num at hh
  have he := pow_le_pow_left₀ (exp_pos (1/2:ℝ)).le hh 2
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact he

private theorem cubic_bound {r : ℝ} (hr : 1000 ≤ r) : 24*(r^2+1) ≤ exp r := by
  have hrp : 0 < r := by linarith
  have h := Real.pow_div_factorial_le_exp r hrp.le 3
  norm_num at h
  have h₂ := one_le_pow₀ (n:=2) (by linarith : 1 ≤ r)
  nlinarith only [h,h₂,mul_nonneg (sq_nonneg r) (show 0 ≤ r-288 by linarith)]

theorem floor_big {r : ℝ} (hr : 1000 ≤ r) : r^2+1 ≤ exp (r-1) := by
  rw [Real.exp_sub,le_div_iff₀ (exp_pos 1)]
  have hh := mul_le_mul_of_nonneg_left exp_one_bound (by positivity : 0 ≤ r^2+1)
  nlinarith only [cubic_bound hr, hh,sq_nonneg r]

/-- The local, first-sheet and higher-sheet gaps all dominate r². -/
theorem gap_lower {r x : ℝ} (hr : 1000 ≤ r) (hx : 0 < x) (hxr : x ≤ r*exp r) :
    r^2 ≤ ArcLoss.windowGap r (r/√x) := by
  have hrp : 0 < r := by linarith
  have he := exp_one_bound
  have hπ := Real.pi_le_four
  have hp : 2*π*exp 1 ≤ r := by
    have hh := mul_le_mul Real.pi_le_four he (exp_pos _).le (by norm_num : (0:ℝ) ≤ 4)
    linarith
  rw [ArcLoss.windowGap,le_min_iff,le_min_iff]
  constructor
  · have hh : 2*π*exp 1*x ≤ r^2*exp r := by
      have h := mul_le_mul hp hxr hx.le hrp.le
      nlinarith only [h]
    have hp1 : 1 ≤ r^2*exp r/(2*π*exp 1*x) :=
      (one_le_div (by positivity)).2 hh
    calc
      _ ≤ r^2*(r^2*exp r/(2*π*exp 1*x)) := le_mul_of_one_le_right (sq_nonneg _) hp1
      _ = _ := by rw [Real.exp_sub,div_pow,Real.sq_sqrt hx.le]; field_simp
  constructor
  · nlinarith only [cubic_bound hr, sq_nonneg r]
  · have h := Real.pow_div_factorial_le_exp r hrp.le 4
    norm_num at h
    have hh : 4*r^3 ≤ exp (r-1) := by
      rw [Real.exp_sub,le_div_iff₀ (exp_pos 1)]
      have hmul := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*r^3)
      nlinarith only [h,hmul,mul_nonneg (pow_nonneg hrp.le 3) (show 0 ≤ r-384 by linarith)]
    have hπ₀ : 1 ≤ π^2 := one_le_pow₀ (by linarith [Real.two_le_pi]) 
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hh,mul_le_mul_of_nonneg_left hπ₀ (exp_pos (r-1)).le]

/-- Normalize the uniform off-window envelope by the saddle exponential. -/
theorem envelope {r x G : ℝ} (hr : 1000 ≤ r) (hx : 0 < x) (hxr : x ≤ r*exp r)
    (hg : exp (r-1) ≤ G) :
    (1+r+π+(r+π)*exp (max 1 (G-ArcLoss.windowGap r (r/√x)))) / exp G ≤
      (1+2*r+2*π)*exp (-(r^2)) := by
  have hfloor := floor_big hr
  have hgap := gap_lower hr hx hxr
  have hmax : max 1 (G-ArcLoss.windowGap r (r/√x)) ≤ G-r^2 := by
    apply max_le <;> linarith
  have hE := Real.exp_le_exp.mpr hmax
  have h1 : 1 ≤ exp (G-r^2) := Real.one_le_exp (by linarith)
  apply (div_le_iff₀ (exp_pos G)).2
  rw [mul_assoc, ← Real.exp_add, show -(r^2)+G = G-r^2 by ring]
  have h₂ := mul_le_mul_of_nonneg_left h1 (by linarith [Real.pi_pos] : 0 ≤ 1+r+π)
  have h₃ := mul_le_mul_of_nonneg_left hE (by linarith [Real.pi_pos] : 0 ≤ r+π)
  linarith only [h₂,h₃]

/-- Errors after multiplication by the reciprocal Gaussian width. -/
def rhs (r x : ℝ) := (2*π+2)*(1+r+π)*√(x*r)*exp (-(r^2)) +
  160*exp 1*√(r/x) + √(8*π)*exp (-(r^3)/8)

private theorem rhs_le {x r : ℝ} (hr : 1000 ≤ r) (hx : 1 ≤ x) (hxr : x ≤ r*exp r) :
    log x * rhs r x ≤ 40*(r^3*exp (-r)) + (320*exp 1)*(r^2/√x) +
      (2*√(8*π))*(r*exp (-r)) := by
  have hrp : 0 < r := by linarith
  have hxp : 0 < x := by linarith
  have hlog : log x ≤ 2*r := by
    have h := Real.log_le_log hxp hxr
    rw [Real.log_mul hrp.ne' (exp_pos r).ne',Real.log_exp] at h
    linarith [Real.log_le_sub_one_of_pos hrp]
  have hroot : √(x*r) ≤ r*exp r := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hx' := mul_le_mul_of_nonneg_right hxr hrp.le
      have h₁ := mul_le_mul_of_nonneg_left (Real.one_le_exp hrp.le) (mul_nonneg (sq_nonneg r) (exp_pos r).le)
      nlinarith only [hx',h₁]
  have h₁ : log x*((2*π+2)*(1+r+π)*√(x*r)*exp (-(r^2))) ≤ 40*(r^3*exp (-r)) := by
    have hpoly : log x*(2*π+2)*(1+r+π)*√(x*r) ≤ 40*r^3*exp r := by
      calc
        _ ≤ (2*r)*10*(2*r)*(r*exp r) := by
          gcongr
          · linarith [Real.pi_le_four]
          · linarith [Real.pi_le_four]
        _ = _ := by ring
    have he : r-r^2 ≤ -r := by nlinarith [mul_nonneg hrp.le (show 0 ≤ r-2 by linarith)]
    calc
      _ = (log x*(2*π+2)*(1+r+π)*√(x*r))*exp (-(r^2)) := by ring
      _ ≤ (40*r^3*exp r)*exp (-(r^2)) := mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
      _ = 40*r^3*exp (r-r^2) := by rw [mul_assoc,← Real.exp_add,sub_eq_add_neg]
      _ ≤ 40*r^3*exp (-r) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
      _ = _ := by ring
  have h₂ : log x*(160*exp 1*√(r/x)) ≤ 320*exp 1*(r^2/√x) := by
    have hs : √r ≤ r := (Real.sqrt_le_iff).2 ⟨hrp.le,by nlinarith [mul_nonneg hrp.le (show 0 ≤ r-1 by linarith)]⟩
    have hh := mul_le_mul hlog hs (Real.sqrt_nonneg _) (show 0 ≤ 2*r by positivity)
    rw [Real.sqrt_div hrp.le]
    have hH := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 160*exp 1/√x)
    simp only [div_eq_mul_inv] at hH ⊢
    linarith only [hH]
  have h₃ : log x*(√(8*π)*exp (-(r^3)/8)) ≤ (2*√(8*π))*(r*exp (-r)) := by
    have he : -(r^3)/8 ≤ -r := by
      have h2 : 9 ≤ r^2 := by nlinarith [sq_nonneg (r-3)]
      nlinarith only [mul_le_mul_of_nonneg_right h2 hrp.le,hrp]
    have hh := mul_le_mul hlog (Real.exp_le_exp.mpr he) (exp_pos _).le (show 0 ≤ 2*r by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (8*π))]
  dsimp [rhs]
  linarith only [h₁,h₂,h₃]

/-- Even after multiplying by log x the relative error bound tends to zero. -/
theorem rhs_rate {r : ℝ → ℝ} (ht : Tendsto r atTop atTop)
    (hx : ∀ᶠ x in atTop, x ≤ r x * exp (r x))
    (hs : Tendsto (fun x => r x^2/√x) atTop (𝓝 0)) :
    Tendsto (fun x => log x * rhs (r x) x) atTop (𝓝 0) := by
  have h₁ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp ht).const_mul 40
  have h₂ := hs.const_mul (320*exp 1)
  have h₃ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (2*√(8*π))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0) tendsto_const_nhds
    (by simpa [Function.comp_def] using (h₁.add h₂).add h₃)
  · filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop 1000] with x hxp hr
    dsimp [rhs]
    positivity [Real.log_nonneg hxp]
  · filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop 1000,hx] with x hxp hr hxr
    simpa using rhs_le hr hxp hxr

end
end KnuthGould.DecayScale
