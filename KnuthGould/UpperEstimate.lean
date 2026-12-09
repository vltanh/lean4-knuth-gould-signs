module

public import KnuthGould.ArcGeometry
public import KnuthGould.ArcIntegral
public import KnuthGould.ArcNormalize
public import KnuthGould.GaussianTail
public import KnuthGould.DecayScale

/-! The entire upper semicircle has the same leading term as its saddle window. -/

@[expose] public section
namespace KnuthGould.UpperEstimate
open Real Set Filter Saddle SaddleWindow ArcIntegral GaussianTail ArcLoss ArcNormalize
open scoped Topology
noncomputable section

theorem centered_bound {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) :
    ∀ᶠ x : ℝ in atTop, let s := upperAt x
      ‖(∫ u in -s.arg..π-s.arg, actual F s x u) - center s * factor s x‖ /
        (‖center s‖*‖factor s x‖) ≤ DecayScale.rhs (radius x) x := by
  filter_upwards [admissible,arc_data,saddle_eq,radius_top.eventually_ge_atTop 1000,
    real_top.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x hd ha he hr ha' hx
  let s := upperAt x
  let r := radius x
  let L := width x
  let G := g r s.arg
  let D := windowGap r L
  let M := outerBound r G D
  let E := 160*exp 1*√(r/x) + √(8*π)*exp (-(r^3)/8)
  obtain ⟨hr₁,hL,hw,hq,hsmall⟩ := hd
  obtain ⟨harg,hstat,hleft,hright,hstrip,hxr⟩ := ha
  have hrp : 0 < r := by dsimp [r]; linarith
  have ht : 0 < √(x*r) := Real.sqrt_pos.mpr (mul_pos hx hrp)
  have hh : 0 < (1+s).re := by change 0 < 1+(upperAt x).re; linarith
  have hfactor := factor_lower hx hr₁ hh
  have hG : r^2+1 ≤ G := (DecayScale.floor_big hr).trans (saddle_floor (by linarith) harg hstat)
  have hD : r^2 ≤ D := DecayScale.gap_lower hr hx hxr
  have HG : G = (Complex.exp s).re := by
    have h := orbit_shift s 0
    simp only [zero_add,LocalModel.orbit,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at h
    change g ‖s‖ s.arg = _
    rw [g_eq,h]
  have hcn : ‖center s‖ = 2*π*exp G := by
    rw [HG]; simp [ArcIntegral.center,Complex.norm_exp,abs_of_pos Real.pi_pos]
  have hc : 0 < ‖center s‖ := by rw [hcn]; positivity
  have hab := bounds hrp.le hG hD hcn
  have bound : ∀ u : ℝ, u+s.arg ∈ Icc 0 π → L ≤ |u| → ‖F (LocalModel.orbit s u)‖ ≤ M := by
    intro u hu hu'
    rw [←orbit_shift]
    apply off_window hf hpos (by change 200≤r; linarith [hr]) harg hstat hu hL
    change L ≤ |u+s.arg-s.arg|
    simpa only [add_sub_cancel_right] using hu'
  have hL' : L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hr₁ hL
    linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hM : 0 ≤ M := by dsimp [M,outerBound]; positivity
  have hlocal := integrated_saddle he hx hr₁ hL hw hq hsmall
  have hp : x*r*L^2 = r^3 := by
    change x*r*(r/√x)^2 = _
    rw [div_pow, Real.sq_sqrt hx.le]; field_simp
  have hp' : -x*r*L^2/8 = -(r^3)/8 := by linarith only [hp]
  change ‖(∫ u in -L..L,localExp s x u)-factor s x‖ / (1/√(x*r)) ≤
    160*exp 1*√(r/x)+√(8*π)*exp (-x*r*L^2/8) at hlocal
  rw [hp'] at hlocal
  have hA := (div_le_iff₀ (one_div_pos.mpr ht)).mp hlocal
  have hfull := full_arc_error (s := s) (n := x) (L := L) (a := -s.arg) (b := π-s.arg)
    (M := M) (Q := factor s x) hf hpos (by linarith) hL hright hstrip
    (fun u hu => bound u ⟨by linarith [hu.1], by linarith [hu.2,harg.2,Real.pi_pos]⟩
      (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]))
    (fun u hu => bound u ⟨by linarith [hu.1,harg.1], by linarith [hu.2]⟩
      (by rw [abs_of_nonneg (hL.trans hu.1)]; exact hu.1)) le_rfl
  have hF : ‖(∫ u in -s.arg..π-s.arg, actual F s x u)-center s*factor s x‖ ≤
      M*(π-2*L)+(1+r+π)*(2*L)+‖center s‖*‖(∫ u in -L..L,localExp s x u)-factor s x‖ := by
    convert hfull using 1; dsimp [r,s,radius]; ring
  have hh' := normalize hr₁ hc ht hfactor hL hL' hM hE hab.1 hab.2 hF hA
  dsimp only
  change _ ≤ (2*π+2)*(1+r+π)*√(x*r)*exp (-(r^2)) + 160*exp 1*√(r/x) + √(8*π)*exp (-(r^3)/8)
  exact hh'.trans_eq (by dsimp [E]; ring)

end
end KnuthGould.UpperEstimate
