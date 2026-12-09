module

public import KnuthGould.WindowAssembly
public import KnuthGould.LocalModel

/-! Replace the actual ODE solution on the central arc by the elementary
saddle integrand and account for both discarded arcs in one inequality. -/
@[expose] public section
namespace KnuthGould.ArcIntegral
open Real Complex Set MeasureTheory LocalModel
noncomputable section

def osc (n u : ℝ) := Complex.exp (-(I*(n:ℂ))*(u:ℂ))
def actual (F : ℂ → ℂ) (s : ℂ) (n u : ℝ) := F (orbit s u) * osc n u
def center (s : ℂ) := (2*Real.pi*I)*Complex.exp (Complex.exp s)
def localExp (s : ℂ) (n u : ℝ) :=
  Complex.exp (Complex.exp (orbit s u) - Complex.exp s - (I*n)*u)

theorem orbit_shift (s : ℂ) (u : ℝ) :
    circleMap 0 ‖s‖ (u+s.arg) = orbit s u := by
  calc
    _ = ((‖s‖:ℂ)*Complex.exp (s.arg*I))*Complex.exp (I*u) := by
      simp only [circleMap,zero_add,Complex.ofReal_add,add_mul,Complex.exp_add]
      rw [mul_comm I (u:ℂ)]; ring
    _ = _ := by rw [Complex.norm_mul_exp_arg_mul_I]; rfl

private theorem norm_osc (n u : ℝ) : ‖osc n u‖ = 1 := by
  simp [osc,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem orbit_near (s : ℂ) (u : ℝ) : ‖orbit s u-s‖ ≤ ‖s‖*|u| := by
  change ‖s*Complex.exp (I*u)-s‖ ≤ _
  rw [← mul_sub_one,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u))

private theorem orbit_norm (s : ℂ) (u : ℝ) : ‖orbit s u‖ = ‖s‖ := by
  simp [orbit, Complex.norm_exp, Complex.mul_re]

theorem central_error {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) {s : ℂ} {n L u : ℝ}
    (hu : |u| ≤ L) (hstrip : |s.im-2*Real.pi| + ‖s‖*L ≤ Real.pi) :
    ‖actual F s n u - center s * localExp s n u‖ ≤ 1+‖s‖+Real.pi := by
  let w := orbit s u
  have hh := (Complex.abs_im_le_norm (w-s)).trans (orbit_near s u)
  rw [Complex.sub_im] at hh
  have hy : |w.im-2*Real.pi| ≤ Real.pi := by
    have ht := abs_add_le (w.im-s.im) (s.im-2*Real.pi)
    rw [sub_add_sub_cancel] at ht
    linarith [mul_le_mul_of_nonneg_left hu (norm_nonneg s)]
  have hmain := WindowAssembly.first_sheet hf hpos hy
  have he : Complex.exp (Complex.exp s) * localExp s n u =
      Complex.exp (Complex.exp w) * osc n u := by
    unfold localExp osc
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    dsimp [w]; ring
  change ‖F w*osc n u - ((2*Real.pi*I)*Complex.exp (Complex.exp s))*localExp s n u‖ ≤ _
  rw [mul_assoc,he,← mul_assoc,← sub_mul,norm_mul,norm_osc,mul_one]
  simpa [w, orbit_norm] using hmain

/-- Finite upper-arc estimate. Any upper bound M on the discarded parts
and any error E for the elementary window integral can be inserted here. -/
theorem full_arc_error {F : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (1+Complex.exp z*F z) z)
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖F (x:ℂ)‖ ≤ 1) {s : ℂ} {n L a b M E : ℝ} {Q : ℂ}
    (ha : a ≤ -L) (hL : 0 ≤ L) (hb : L ≤ b)
    (hstrip : |s.im-2*Real.pi| + ‖s‖*L ≤ Real.pi)
    (hleft : ∀ u ∈ Icc a (-L), ‖F (orbit s u)‖ ≤ M)
    (hright : ∀ u ∈ Icc L b, ‖F (orbit s u)‖ ≤ M)
    (hlocal : ‖(∫ u in -L..L, localExp s n u)-Q‖ ≤ E) :
    ‖(∫ u in a..b, actual F s n u)-center s*Q‖ ≤
      M*((-L-a)+(b-L)) + (1+‖s‖+Real.pi)*(L-(-L)) + ‖center s‖*E := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt)
  have hg : Continuous (fun u => center s*localExp s n u) := by
    unfold localExp orbit; fun_prop
  have hF : Continuous (actual F s n) := by
    unfold actual orbit osc; fun_prop
  apply WindowAssembly.split_error ha (by linarith) hb hF hg
  · intro u hu
    simpa only [actual,norm_mul,norm_osc,mul_one] using hleft u hu
  · intro u hu
    simpa only [actual,norm_mul,norm_osc,mul_one] using hright u hu
  · intro u hu
    exact central_error hf hpos (abs_le.mpr hu) hstrip
  · rw [intervalIntegral.integral_const_mul,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left hlocal (norm_nonneg _)

end
end KnuthGould.ArcIntegral
