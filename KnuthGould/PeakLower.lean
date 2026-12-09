module

public import KnuthGould.CoefficientPeak
public import KnuthGould.Amplitude
public import KnuthGould.BellReference
public import KnuthGould.SaddleGeometry

/-! Residuals of both signs attain the sharp lower exponential rate relative
to the Bell denominator within every sufficiently large multiplicative window. -/

@[expose] public section

namespace KnuthGould.PeakLower
open Filter Real SignedMass Contour CoefficientPeak
open scoped Topology
noncomputable section

/-- Index of a largest signed term of the residual generating function at radius r. -/
def signedIndex (s r : ℝ) := index (fun n => max (s*coeff rho n) 0) r

private theorem signed_peak {s b : ℝ} (hs : |s| = 1) (hb : b < -(2*Real.pi^2)) :
    Tendsto (fun r => (signedIndex s r : ℝ)/(r*exp r)) atTop (𝓝 1) ∧
    ∀ᶠ r in atTop, let n := signedIndex s r
                  0 < s*rho n ∧ b < (log (n:ℝ))^2/n * log (s*rho n / BellReference.scalar n) := by
  let a := fun n => max (s * coeff rho n) 0
  let B := fun n : ℕ => BellReference.scalar n / n.factorial
  have ha n : 0 ≤ a n := le_max_right _ _
  have hsum (r : ℝ) (hr : 0 ≤ r) : HasSum (fun n => a n*r^n) (mass rho s r) :=
    (summable_mass Amplitude.series hs hr).hasSum
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < mass rho s r := by
    filter_upwards [eventually_gt_atTop (2*Real.pi)] with r hr
    obtain ⟨x,hx,hxr,-⟩ := MassRate.real_radius hr
    rw [← hxr]
    exact (Real.exp_pos _).trans_le (Amplitude.signed_mass_lower hs x)
  have hB n : 0 < B n := div_pos (BellReference.scalar_pos _) (by positivity)
  have hBw n (r : ℝ) (hr : 0 < r) : B n*r^n ≤ exp (exp r-1) := by
    simpa [B,div_mul_eq_mul_div] using BellReference.weighted_le n hr.le
  refine ⟨index_limit ha hsum hpos (Amplitude.signed_mass_rate hs),?_⟩
  have hw := scalar_index_eventually ha hsum hpos (Amplitude.signed_mass_rate hs) hB hBw hb
  filter_upwards [hw] with r hw
  let n := signedIndex s r
  obtain ⟨hap,ht⟩ := hw
  change 0 < max (s*coeff rho n) 0 at hap
  have hc := (lt_max_iff.mp hap).resolve_right (lt_irrefl (0:ℝ))
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hex : a n = s*rho n / n.factorial := by
    change max (s*coeff rho n) 0 = _
    rw [max_eq_left hc.le, coeff, mul_div_assoc]
  have hapos : 0 < a n := hap
  rw [hex] at hapos
  refine ⟨(div_pos_iff_of_pos_right hf).mp hapos,?_⟩
  have he : a n / B n = s*rho n / BellReference.scalar n := by
    rw [hex]; dsimp [B]; field_simp [hf.ne',(BellReference.scalar_pos n).ne']
  change b < (log (n:ℝ))^2/n * log (a n / B n) at ht
  rwa [he] at ht

/-- Arbitrarily large indices of either sign reach every rate below −2π². -/
theorem signed_scalar_excursions {s : ℝ} (hs : |s| = 1) {b : ℝ}
    (hb : b < -(2*Real.pi^2)) (N : ℕ) :
    ∃ n ≥ N, 0 < s*rho n ∧ b < (log (n:ℝ))^2/n * log (s*rho n / BellReference.scalar n) := by
  obtain ⟨hi,hw⟩ := signed_peak hs hb
  obtain ⟨r,hn,hy⟩ := (((index_top_of_scale hi).eventually_ge_atTop N).and hw).exists
  exact ⟨signedIndex s r,hn,hy⟩

/-- Fix any fractional width and any logarithmic rate below −2π². Every
sufficiently large integer window [N,(1+ε)N] contains a coefficient of the
specified sign beyond the given rate. -/
theorem signed_window {s ε b : ℝ} (hs : |s| = 1) (hε : 0 < ε) (hb : b < -(2*Real.pi^2)) :
    ∀ᶠ N : ℕ in atTop, ∃ n ≥ N, (n:ℝ) ≤ (1+ε)*N ∧
      0 < s*rho n ∧ b < (log (n:ℝ))^2/n * log (s*rho n / BellReference.scalar n) := by
  obtain ⟨hi,hw⟩ := signed_peak hs hb
  let k := 1+ε/2
  let x := fun N : ℕ => k*(N:ℝ)
  let width := fun N => Saddle.principalAt (x N)
  have hk : 1 < k := by dsimp [k]; linarith
  have hk' : k < 1+ε := by dsimp [k]; linarith
  have hkp : 0 < k := by linarith
  have hxt : Tendsto x atTop atTop := by
    exact tendsto_atTop_mono (fun N : ℕ => show (N:ℝ) ≤ k*(N:ℝ) from
      le_mul_of_one_le_left (Nat.cast_nonneg _) hk.le) tendsto_natCast_atTop_atTop
  have hrt : Tendsto width atTop atTop := Saddle.principalAt_top.comp hxt
  have he := hxt.eventually Saddle.principalAt_mul_exp
  have ht : Tendsto (fun N : ℕ => (signedIndex s (width N):ℝ) / N) atTop (𝓝 k) := by
    have ht := (hi.comp hrt).const_mul k
    apply (show Tendsto _ _ (𝓝 k) by simpa using ht).congr'
    filter_upwards [he, eventually_gt_atTop (0:ℕ)] with N hN hNp
    change width N * exp (width N) = k*(N:ℝ) at hN
    rw [hN]
    field_simp [hkp.ne']
  filter_upwards [ht.eventually_const_lt hk, ht.eventually_lt_const hk', hrt.eventually hw,
    eventually_gt_atTop (0:ℕ)] with N hL hU hp hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL' := (lt_div_iff₀ hn).mp hL
  have hU' := (div_lt_iff₀ hn).mp hU
  rw [one_mul] at hL'
  exact ⟨signedIndex s (width N),by exact_mod_cast hL'.le,hU'.le,hp⟩

/-- Each sufficiently large fixed-relative-width interval contains both strict signs. -/
theorem both_signs_window {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∃ n ≥ N, (n:ℝ) ≤ (1+ε)*N ∧ 0 < rho n) ∧
      (∃ n ≥ N, (n:ℝ) ≤ (1+ε)*N ∧ rho n < 0) := by
  let b := -(2*Real.pi^2)-1
  have hb : b < -(2*Real.pi^2) := by dsimp [b]; linarith
  filter_upwards [signed_window (s:=1) (by norm_num) hε hb,
    signed_window (s:= -1) (by norm_num) hε hb] with N hplus hminus
  obtain ⟨i,hi,hi',hip,_⟩ := hplus
  obtain ⟨j,hj,hj',hjn,_⟩ := hminus
  exact ⟨⟨i,hi,hi',by simpa using hip⟩,⟨j,hj,hj',by simpa using hjn⟩⟩

end
end KnuthGould.PeakLower
