module

public import KnuthGould.PhaseDerivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round

/-! Integer sign transfer for the explicit Gould saddle phase. -/

@[expose] public section
open Filter Set Real
open scoped Topology
noncomputable section
namespace KnuthGould.Saddle

/-- Magnitude of the leading upper Gaussian saddle contribution. -/
def gaussianMagnitude (x : ℝ) :=
  exp (x * (action (upperAt x)).re) / sqrt (2*π*x*‖1+upperAt x‖)

/-- The complex leading upper Gaussian, with its continuously unwrapped phase. -/
def gaussianTerm (x : ℝ) : ℂ :=
  (gaussianMagnitude x : ℂ) * Complex.exp (-(gaussianPhase x : ℂ) * Complex.I)

theorem upperAt_ne_zero (x : ℝ) : upperAt x ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  change height (parameter (log x)) = 0 at h'
  exact (height_pos _).ne' h'

theorem gaussianMagnitude_pos {x : ℝ} (hx : 0<x) : 0<gaussianMagnitude x := by
  have hn : 1+upperAt x ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [Complex.add_im,Complex.one_im,Complex.zero_im,zero_add] at h'
    exact (height_pos (parameter (log x))).ne' h'
  have hp := norm_pos_iff.mpr hn
  unfold gaussianMagnitude
  positivity

theorem gaussianTerm_norm {x : ℝ} (hx : 0<x) : ‖gaussianTerm x‖=gaussianMagnitude x := by
  simp [gaussianTerm,Complex.norm_exp,Complex.mul_re,abs_of_pos (gaussianMagnitude_pos hx)]

theorem gaussianTerm_ne_zero {x : ℝ} (hx : 0<x) : gaussianTerm x ≠ 0 :=
  norm_pos_iff.mp ((gaussianTerm_norm hx).symm ▸ gaussianMagnitude_pos hx)

theorem gaussianTerm_sine {x : ℝ} (hx : 0<x) :
    sin (-(gaussianTerm x).arg) = sin (gaussianPhase x) := by
  have him : (gaussianTerm x).im = -(gaussianMagnitude x * sin (gaussianPhase x)) := by
    simp [gaussianTerm,Complex.mul_im,Complex.mul_re,Complex.exp_im]
  have h := Complex.norm_mul_sin_arg (gaussianTerm x)
  rw [gaussianTerm_norm hx,him] at h
  rw [sin_neg]
  have hh : gaussianMagnitude x * (sin (gaussianTerm x).arg + sin (gaussianPhase x)) = 0 := by
    rw [mul_add]; linarith
  have := (mul_eq_zero.mp hh).resolve_left (gaussianMagnitude_pos hx).ne'
  linarith

/-- The needed integer approximation. The amplitude is positive and the absolute
sine error is little-o of the angular distance between adjacent integer samples. -/
def IntegerSineEstimate (f A : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < A n) ∧ Tendsto
    (fun n : ℕ => log (n : ℝ) * |f n / A n - sin (gaussianPhase n)|) atTop (𝓝 0)

private theorem phase_regular : ∃ B : ℝ, 2 ≤ B ∧ ∀ x ≥ B,
    DifferentiableAt ℝ gaussianPhase x ∧ π < log x * deriv gaussianPhase x := by
  have h : ∀ᶠ x : ℝ in atTop,
      DifferentiableAt ℝ gaussianPhase x ∧ π < log x * deriv gaussianPhase x := by
    filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_gt_atTop (logIndex 1),
      gaussianPhase_deriv_limit.eventually (lt_mem_nhds (show π < 2*π by linarith [pi_pos]))]
      with x hx hl he using ⟨(gaussianPhase_hasDerivAt hx hl).differentiableAt,he⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  exact ⟨max 2 b,le_max_left _ _,fun x hx => hb x ((le_max_right _ _).trans hx)⟩

private theorem phase_mvt {a b B : ℝ} (hB : ∀ x ≥ B, DifferentiableAt ℝ gaussianPhase x)
    (ha : B ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, deriv gaussianPhase c * (b-a) = gaussianPhase b - gaussianPhase a := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope gaussianPhase hab
    (fun x hx => (hB x (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (ha.trans hx.1.le)).differentiableWithinAt)
  exact ⟨c,hc,(eq_div_iff (sub_ne_zero.mpr hab.ne')).1 he⟩

private theorem phase_span {B a b n : ℝ} (hB : 2 ≤ B)
    (h : ∀ x ≥ B, DifferentiableAt ℝ gaussianPhase x ∧ π < log x * deriv gaussianPhase x)
    (ha : B ≤ a) (hab : a < b) (hbn : b ≤ n^2) (_hn : 1 < n) :
    π * (b-a) < (2*log n) * (gaussianPhase b - gaussianPhase a) := by
  obtain ⟨c,hc,he⟩ := phase_mvt (fun x hx => (h x hx).1) ha hab
  have hB' := ha.trans hc.1.le
  have hlog := log_pos (show 1<c by linarith)
  have hval := (h c hB').2
  have hd : 0 < deriv gaussianPhase c := pos_of_mul_pos_right (pi_pos.trans hval) hlog.le
  have hc' : log c ≤ 2*log n := by
    have hg := log_le_log (show 0<c by linarith) (hc.2.le.trans hbn)
    simpa using hg
  have hs := hval.trans_le (mul_le_mul_of_nonneg_right hc' hd.le)
  rw [←he]
  simpa [mul_assoc] using mul_lt_mul_of_pos_right hs (sub_pos.mpr hab)

private theorem nearest_level (p : ℝ) :
    ∃ k : ℤ, |p-k*π| ≤ (π/2)*|sin p| := by
  let k := round (p/π)
  have hb := abs_sub_round (p/π)
  have hid : p-(k:ℝ)*π = (p/π-(k:ℝ))*π := by field_simp [pi_ne_zero]
  have hdist : |p-(k:ℝ)*π| ≤ π/2 := by
    rw [hid,abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_right hb pi_pos.le).trans_eq (by ring)
  have hs := mul_abs_le_abs_sin hdist
  rw [sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul] at hs
  refine ⟨k,?_⟩
  have := mul_le_mul_of_nonneg_left hs (show 0 ≤ π/2 by positivity)
  convert this using 1; field_simp [pi_ne_zero]

private theorem small_sine_of_wrong {x y a : ℝ} (ha : 0<a) (h : x*y ≤ 0) :
    |y| ≤ |x/a-y| := by
  rcases le_or_gt 0 y with hy|hy
  · by_cases h0 : y=0
    · simp [h0]
    have hx := nonpos_of_mul_nonpos_left h (lt_of_le_of_ne hy (Ne.symm h0))
    rw [abs_of_nonneg hy,abs_of_nonpos (by linarith [div_nonpos_of_nonpos_of_nonneg hx ha.le] :
      x/a-y ≤ 0)]
    linarith [div_nonpos_of_nonpos_of_nonneg hx ha.le]
  · have hx := nonneg_of_mul_nonpos_left h hy
    rw [abs_of_neg hy,abs_of_nonneg (by linarith [div_nonneg hx ha.le] : 0≤x/a-y)]
    linarith [div_nonneg hx ha.le]

/-- Every zero or discrepancy in sign occurs within an arbitrarily small real-index
distance of a predicted crossing. This permits an exact zero at the integer itself. -/
theorem wrong_sign_near_crossing {f A : ℕ → ℝ} (h : IntegerSineEstimate f A)
    {e : ℝ} (he : 0<e) : ∀ᶠ n : ℕ in atTop,
      f n * sin (gaussianPhase n) ≤ 0 →
        ∃ (t : ℝ) (k : ℤ), |t-n| ≤ e ∧ gaussianPhase t = k*π := by
  obtain ⟨B,hB,hreg⟩ := phase_regular
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.1,h.2.eventually (gt_mem_nhds he),hn.eventually_ge_atTop (B+e+2)]
    with n hA herr hnlarge hwrong
  have hlog := log_pos (show 1<(n:ℝ) by linarith)
  have hsq : (n:ℝ)+e ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  obtain ⟨k,hk⟩ := nearest_level (gaussianPhase n)
  have hs := small_sine_of_wrong hA hwrong
  have hz := mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    (by positivity : 0≤2*log (n:ℝ))
  have he' : 2*log (n:ℝ)*|gaussianPhase n-(k:ℝ)*π| < π*e := by
    calc
      _ ≤ _ := hz
      _ = π*(log (n:ℝ)*|f n/A n - sin (gaussianPhase n)|) := by ring
      _ < _ := mul_lt_mul_of_pos_left herr pi_pos
  have hminus := phase_span hB hreg (show B ≤ (n:ℝ)-e by linarith)
    (show (n:ℝ)-e<n by linarith) (show (n:ℝ)≤(n:ℝ)^2 by linarith) (show 1<(n:ℝ) by linarith)
  have hplus := phase_span hB hreg (show B ≤ (n:ℝ) by linarith)
    (show (n:ℝ)<n+e by linarith) hsq (show 1<(n:ℝ) by linarith)
  have hb₁ := le_abs_self (gaussianPhase n - (k:ℝ)*π)
  have hb₂ := neg_le_abs (gaussianPhase n - (k:ℝ)*π)
  have hlo : gaussianPhase ((n:ℝ)-e) ≤ (k:ℝ)*π := by
    by_contra! hg
    nlinarith [mul_le_mul_of_nonneg_left hb₁ (show 0≤2*log (n:ℝ) by positivity),
      mul_pos hlog (sub_pos.mpr hg)]
  have hhi : (k:ℝ)*π ≤ gaussianPhase ((n:ℝ)+e) := by
    by_contra! hg
    nlinarith [mul_le_mul_of_nonneg_left hb₂ (show 0≤2*log (n:ℝ) by positivity),
      mul_pos hlog (sub_pos.mpr hg)]
  obtain ⟨t,ht,htp⟩ := intermediate_value_Icc (show (n:ℝ)-e ≤ n+e by linarith)
    (show ContinuousOn gaussianPhase (Icc ((n:ℝ)-e) (n+e)) from
      fun y hy => (hreg y (by linarith [hy.1])).1.continuousAt.continuousWithinAt) ⟨hlo,hhi⟩
  exact ⟨t,k,abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,htp⟩


private theorem phase_deriv_zero : Tendsto (deriv gaussianPhase) atTop (𝓝 0) := by
  have h := gaussianPhase_deriv_limit.div_atTop tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  field_simp [(log_pos hx).ne']

theorem phase_branch : ∃ B : ℝ, 2 ≤ B ∧ StrictMonoOn gaussianPhase (Ici B) ∧
    ∀ x ≥ B, ∀ y ≥ B, |gaussianPhase x - gaussianPhase y| ≤ (π/8)*|x-y| := by
  obtain ⟨B,hB,h⟩ := phase_regular
  have hlim := phase_deriv_zero.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < π/8 by
    rw [abs_zero]; positivity))
  obtain ⟨C,hC⟩ := eventually_atTop.1 hlim
  let D := max B C
  have hb : B≤D := le_max_left _ _
  have hc : C≤D := le_max_right _ _
  have mono : StrictMonoOn gaussianPhase (Ici D) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (h x (hb.trans hx)).1.continuousAt.continuousWithinAt
    · intro x hx
      have hx' : D≤x := interior_subset hx
      have hlog := log_pos (show 1<x by linarith)
      exact pos_of_mul_pos_right (pi_pos.trans (h x (hb.trans hx')).2) hlog.le
  refine ⟨D,hB.trans hb,mono,?_⟩
  intro x hx y hy
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Ici D) (f := gaussianPhase)
    (fun z hz => (h z (hb.trans hz)).1.hasDerivAt.hasDerivWithinAt)
    (fun z hz => show ‖deriv gaussianPhase z‖ ≤ π/8 from (hC z (hc.trans hz)).le)
    (convex_Ici _) hy hx
  simpa [Real.norm_eq_abs] using hh

private theorem unique_nearby_crossing {B t s : ℝ} {j k : ℤ} (hm : StrictMonoOn gaussianPhase (Ici B))
    (hL : ∀ x ≥ B, ∀ y ≥ B, |gaussianPhase x - gaussianPhase y| ≤ (π/8)*|x-y|)
    (ht : B≤t) (hs : B≤s) (hd : |s-t| ≤ 4)
    (hj : gaussianPhase t=j*π) (hk : gaussianPhase s=k*π) : s=t := by
  have hb := hL s hs t ht
  have hlt : |gaussianPhase s-gaussianPhase t|<π := by
    calc
      _ ≤ _ := hb
      _ ≤ π/8*4 := mul_le_mul_of_nonneg_left hd (by positivity)
      _ < _ := by linarith [pi_pos]
  have hzero : sin (gaussianPhase s-gaussianPhase t)=0 := by
    rw [hj,sin_sub_int_mul_pi,hk,sin_int_mul_pi,mul_zero]
  obtain ⟨h₁,h₂⟩ := abs_lt.1 hlt
  rcases lt_trichotomy s t with h|h|h
  · have hneg := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (hm hs ht h)) h₁
    linarith
  · exact h
  · have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hm ht hs h)) h₂
    linarith

/-- In a fixed interval around any sufficiently late crossing the sampled signs
switch exactly once after zeros are deleted. The endpoints straddle the uncertainty
window. For example the floor of t minus one and the floor of t plus two do so. -/
theorem one_switch_at_crossing {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∀ᶠ t : ℝ in atTop, ∀ j : ℤ, gaussianPhase t=j*π → ∀ l r : ℕ,
      t-3 ≤ l → (l:ℝ)<t-1/4 → t+1/4<(r:ℝ) → (r:ℝ)≤t+3 →
      ∃ m ∈ Ioc l r, 0 < (-1:ℝ)^j*f m ∧
        (∀ i ∈ Ico l m, (-1:ℝ)^j*f i ≤ 0) ∧
        (∀ i ∈ Icc m r, 0 ≤ (-1:ℝ)^j*f i) ∧ (-1:ℝ)^j*f l < 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (wrong_sign_near_crossing hf (show 0<(1/4:ℝ) by norm_num))
  obtain ⟨B,_,hm,hL⟩ := phase_branch
  filter_upwards [eventually_ge_atTop (B+5),eventually_ge_atTop ((N:ℝ)+4)] with t ht hT
  intro j hj l r hlo hll hrr hhi
  have hlr : l ≤ r := by exact_mod_cast (show (l:ℝ) ≤ r by linarith)
  have hlocal (n : ℕ) (hn : n ∈ Icc l r) (hd : 1/4 < |(n:ℝ)-t|) :
      0 < ((-1:ℝ)^j*f n) * sin (gaussianPhase n - gaussianPhase t) := by
    have hn' : (l:ℝ) ≤ n := by exact_mod_cast hn.1
    have hn'' : (n:ℝ) ≤ r := by exact_mod_cast hn.2
    have hnN : N ≤ n := by exact_mod_cast (show (N:ℝ)≤n by linarith)
    have hp : 0 < f n * sin (gaussianPhase n) := by
      by_contra! hwrong
      obtain ⟨s,k,hs,hk⟩ := hN n hnN hwrong
      obtain ⟨hs₁,hs₂⟩ := abs_le.1 hs
      have he := unique_nearby_crossing hm hL (by linarith : B≤t)
        (by linarith : B≤s) (abs_le.2 ⟨by linarith,by linarith⟩) hj hk
      rw [he,abs_sub_comm] at hs
      linarith
    rw [hj,sin_sub_int_mul_pi,neg_one_zpow_eq_ite]
    split <;> simpa using hp
  have bound (n : ℕ) (hn : n ∈ Icc l r) : |gaussianPhase n-gaussianPhase t|<π := by
    have h₁ : (l:ℝ) ≤ n := by exact_mod_cast hn.1
    have h₂ : (n:ℝ) ≤ r := by exact_mod_cast hn.2
    calc
      _ ≤ _ := hL n (by linarith) t (by linarith)
      _ ≤ π/8*3 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith,by linarith⟩) (by positivity)
      _ < _ := by linarith [pi_pos]
  have left (n : ℕ) (hn : n ∈ Icc l r) (hn' : (n:ℝ)<t-1/4) : 0 < -((-1:ℝ)^j*f n) := by
    have hl : (l:ℝ)≤n := by exact_mod_cast hn.1
    have hd : (1/4:ℝ) < |(n:ℝ)-t| := by rw [abs_of_neg (by linarith : (n:ℝ)-t<0)]; linarith
    have hneg := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (hm (by linarith : B≤(n:ℝ))
      (by linarith : B≤t) (by linarith))) (abs_lt.1 (bound n hn)).1
    exact neg_pos.mpr (neg_of_mul_pos_left (hlocal n hn hd) hneg.le)
  have right (n : ℕ) (hn : n ∈ Icc l r) (hn' : t+1/4<(n:ℝ)) : -((-1:ℝ)^j*f n) < 0 := by
    have hl : (l:ℝ)≤n := by exact_mod_cast hn.1
    have hd : (1/4:ℝ) < |(n:ℝ)-t| := by rw [abs_of_pos (by linarith : 0<(n:ℝ)-t)]; linarith
    have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hm (by linarith : B≤t)
      (by linarith : B≤(n:ℝ)) (by linarith))) (abs_lt.1 (bound n hn)).2
    exact neg_neg_of_pos (pos_of_mul_pos_left (hlocal n hn hd) hpos.le)
  obtain ⟨m,hm',hf',ha,hb⟩ := single_crossing_window (fun i => -((-1:ℝ)^j*f i))
    (t := t) (e := 1/4) (by norm_num) hlr (left l ⟨le_rfl,hlr⟩ hll)
    (right r ⟨hlr,le_rfl⟩ hrr) left right
  exact ⟨m,hm',by simpa using hf',fun i hi => by simpa using ha i hi,
    fun i hi => by simpa using hb i hi,by simpa using left l ⟨le_rfl,hlr⟩ hll⟩


/-- Each sufficiently late predicted crossing has a unique actual change mark. -/
theorem unique_crossing_mark {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∀ᶠ t : ℝ in atTop, ∀ j : ℤ, gaussianPhase t=j*π → ∃! m, CrossingMark f j t m := by
  filter_upwards [one_switch_at_crossing hf,eventually_ge_atTop (4:ℝ)] with t h ht
  intro j hj
  have h₁ := Nat.floor_le (show 0≤t by linarith)
  have h₂ := Nat.lt_floor_add_one t
  have hq : 1≤⌊t⌋₊ := by exact_mod_cast (show (1:ℝ)≤(⌊t⌋₊:ℝ) by linarith)
  have hc : ((⌊t⌋₊-1:ℕ):ℝ) = (⌊t⌋₊:ℝ)-1 := by rw [Nat.cast_sub hq]; norm_num
  obtain ⟨m,hm,hp,hl,hr⟩ := h j hj (⌊t⌋₊-1) (⌊t⌋₊+2)
    (by rw [hc]; linarith) (by rw [hc]; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨m,⟨hm,hp,hl,hr⟩,?_⟩
  intro n hn
  rcases lt_trichotomy n m with hlt|he|hgt
  · exact False.elim ((not_lt_of_ge (hl n ⟨hn.1.1.le,hlt⟩)) hn.2.1)
  · exact he
  · exact False.elim ((not_lt_of_ge (hn.2.2.1 m ⟨hm.1.le,hgt⟩)) hp)

theorem CrossingMark.distance {f : ℕ → ℝ} {j : ℤ} {t : ℝ} {m : ℕ}
    (h : CrossingMark f j t m) (ht : 0≤t) : |(m:ℝ)-t| ≤ 3 := by
  have h₁ := Nat.floor_le ht
  have h₂ := Nat.lt_floor_add_one t
  have hl : ⌊t⌋₊ ≤ m+1 := by have := h.1.1; omega
  have hr := h.1.2
  have h₃ : (⌊t⌋₊:ℝ) ≤ m+1 := by exact_mod_cast hl
  have h₄ : (m:ℝ) ≤ (⌊t⌋₊:ℝ)+2 := by exact_mod_cast hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem phase_double : ∀ᶠ x : ℝ in atTop,
    gaussianPhase x + π < gaussianPhase (2*x) := by
  obtain ⟨B,hB,hreg⟩ := phase_regular
  have hlim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually
    (gt_mem_nhds (show 0 < (1/2:ℝ) by norm_num))
  filter_upwards [eventually_ge_atTop B,hlim] with x hx hl
  have hx' : 0 < x := by linarith
  have hlog := log_pos (show 1<x by linarith)
  have hsmall : 2*log x < x := by
    have h := (div_lt_iff₀ hx').mp hl
    linarith
  have hspan := phase_span hB hreg hx (show x < 2*x by linarith)
    (show 2*x ≤ x^2 by nlinarith [mul_nonneg hx'.le (show 0 ≤ x-2 by linarith)])
    (show 1<x by linarith)
  by_contra! hbad
  nlinarith [mul_nonneg hlog.le (show 0 ≤ gaussianPhase x + π - gaussianPhase (2*x) by linarith),
    mul_pos pi_pos (sub_pos.mpr hsmall)]

/-- Every sufficiently late real starting point has a unique later phase level
exactly π higher. It occurs before doubling the index. -/
theorem next_level_exists : ∀ᶠ x : ℝ in atTop,
    ∃! y, x<y ∧ gaussianPhase y=gaussianPhase x+π := by
  obtain ⟨B,_,hm,_⟩ := phase_branch
  obtain ⟨C,_,hreg⟩ := phase_regular
  filter_upwards [phase_double,eventually_ge_atTop B,eventually_ge_atTop C,
    eventually_gt_atTop (0:ℝ)] with x hd hx hc hxpos
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (show x ≤ 2*x by linarith)
    (show ContinuousOn gaussianPhase (Icc x (2*x)) from
      fun z hz => (hreg z (hc.trans hz.1)).1.continuousAt.continuousWithinAt)
    (show gaussianPhase x+π ∈ Icc (gaussianPhase x) (gaussianPhase (2*x)) from
      ⟨by linarith [pi_pos],hd.le⟩)
  have hy' : x<y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith [pi_pos])
  exact ⟨y,⟨hy',he⟩,fun z hz => hm.injOn (hx.trans hz.1.le) (hx.trans hy.1) (hz.2.trans he.symm)⟩

/-- Gaps between any consecutive real phase levels have the half-log constant. -/
theorem consecutive_level_gap {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hnext : ∀ᶠ n in atTop, x n < y n ∧ gaussianPhase (y n)=gaussianPhase (x n)+π) :
    Tendsto (fun n => (y n-x n)/log (x n)) atTop (𝓝 (1/2:ℝ)) := by
  classical
  obtain ⟨B,_,hreg⟩ := phase_regular
  obtain ⟨D,_,hm,_⟩ := phase_branch
  let P (n : ℕ) (c : ℝ) := c ∈ Ioo (x n) (y n) ∧ c ≤ 2*x n ∧
    deriv gaussianPhase c * (y n-x n) = π
  have hex : ∀ᶠ n in atTop, ∃ c, P n c := by
    filter_upwards [hnext,hx.eventually_ge_atTop B,hx.eventually_ge_atTop D,
      hx.eventually_gt_atTop 0,hx.eventually phase_double] with n hn hb hd hpos h2
    have hupper : y n ≤ 2*x n := by
      by_contra! hh
      have hphi := hm (show 2*x n ∈ Ici D from by change D≤_; linarith)
        (hd.trans hn.1.le) hh
      linarith [hn.2]
    obtain ⟨c,hc,he⟩ := phase_mvt (fun z hz => (hreg z hz).1) hb hn.1
    exact ⟨c,hc,hc.2.le.trans hupper,by linarith [hn.2]⟩
  let c (n : ℕ) := if h : ∃ z, P n z then h.choose else x n
  have hc : ∀ᶠ n in atTop, P n (c n) := by
    filter_upwards [hex] with n hn
    simpa [c,hn] using hn.choose_spec
  have hctop : Tendsto c atTop atTop := tendsto_atTop_mono' atTop (hc.mono fun n hn => hn.1.1.le) hx
  have hratio : Tendsto (fun n => log (c n)/log (x n)) atTop (𝓝 1) := by
    have hupper := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := log 2)).div_atTop (tendsto_log_atTop.comp hx))
    rw [add_zero] at hupper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [hc,hx.eventually_gt_atTop 1] with n hn hb
      exact (one_le_div (log_pos hb)).2 (log_le_log (zero_lt_one.trans hb) hn.1.1.le)
    · filter_upwards [hc,hx.eventually_gt_atTop 1] with n hn hb
      have hp := zero_lt_one.trans hb
      have h := log_le_log (hp.trans hn.1.1) hn.2.1
      rw [log_mul (by norm_num) hp.ne'] at h
      have hl := log_pos hb
      dsimp [Function.comp_def]
      apply (div_le_iff₀ hl).2
      field_simp [hl.ne']; linarith
  have hd := gaussianPhase_deriv_limit.comp hctop
  have h := ((tendsto_const_nhds (x := π)).div hd (by positivity)).mul hratio
  rw [show π/(2*π)*1 = (1/2:ℝ) by field_simp [pi_ne_zero]] at h
  apply h.congr'
  filter_upwards [hc,hx.eventually_gt_atTop 1] with n hn hx'
  have hl := log_pos (hx'.trans hn.1.1)
  have hd' : deriv gaussianPhase (c n) ≠ 0 := by
    intro hz
    have he := hn.2.2; rw [hz,zero_mul] at he
    exact pi_ne_zero he.symm
  dsimp [Function.comp_def]
  rw [← hn.2.2]
  field_simp [hl.ne', (log_pos hx').ne', hd']


private theorem bounded_over_log {x d : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hd : ∀ᶠ n in atTop, |d n| ≤ 3) :
    Tendsto (fun n => d n / log (x n)) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := (-3:ℝ))).div_atTop ht)
    ((tendsto_const_nhds (x := (3:ℝ))).div_atTop ht)
  · filter_upwards [hd,hx.eventually_gt_atTop 1] with n hn hp
    exact div_le_div_of_nonneg_right (abs_le.1 hn).1 (log_pos hp).le
  · filter_upwards [hd,hx.eventually_gt_atTop 1] with n hn hp
    exact div_le_div_of_nonneg_right (abs_le.1 hn).2 (log_pos hp).le

/-- Actual marks at consecutive levels have gaps asymptotic to one half the
logarithm of the starting *integer* index. The assumptions on the marks are
supplied by `unique_crossing_mark` under the single integer approximation. -/
theorem observed_mark_gap {f : ℕ → ℝ} {x y : ℕ → ℝ} {j : ℕ → ℤ} {m r : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hlevels : ∀ᶠ n in atTop, x n < y n ∧ gaussianPhase (y n)=gaussianPhase (x n)+π)
    (hmarks : ∀ᶠ n in atTop, CrossingMark f (j n) (x n) (m n) ∧
        CrossingMark f (j n + 1) (y n) (r n)) :
    Tendsto (fun n => ((r n:ℝ) - (m n:ℝ))/log (m n)) atTop (𝓝 (1/2:ℝ)) := by
  have hxm : ∀ᶠ n in atTop, |(m n:ℝ)-x n| ≤ 3 := by
    filter_upwards [hmarks,hx.eventually_ge_atTop 0] with n h hp using h.1.distance hp
  have hyr : ∀ᶠ n in atTop, |(r n:ℝ)-y n| ≤ 3 := by
    filter_upwards [hmarks,hlevels,hx.eventually_ge_atTop 0] with n h hl hp
    exact h.2.distance (hp.trans hl.1.le)
  have hm := bounded_over_log hx hxm
  have hr := bounded_over_log hx hyr
  have hnum := ((consecutive_level_gap hx hlevels).add hr).sub hm
  simp only [add_zero,sub_zero] at hnum
  have hfrac := hm.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx)
  have hrat : Tendsto (fun n => (m n:ℝ)/x n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hfrac
    rw [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [hx.eventually_gt_atTop 1] with n hn
    dsimp [Function.comp_def]
    field_simp [(log_pos hn).ne',(zero_lt_one.trans hn).ne']; ring
  have hlog := (hrat.log one_ne_zero).div_atTop (tendsto_log_atTop.comp hx)
  have hden : Tendsto (fun n => log (m n:ℝ)/log (x n)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hlog
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hx.eventually_gt_atTop 4,hxm] with n hx' hnear
    have hmp : 0 < (m n:ℝ) := by linarith [(abs_le.1 hnear).1]
    have hp : 1 < x n := by linarith
    dsimp [Function.comp_def]
    rw [log_div hmp.ne' (zero_lt_one.trans hp).ne']
    field_simp [(log_pos hp).ne']; ring
  have hall := hnum.div hden one_ne_zero
  rw [div_one] at hall
  apply hall.congr'
  filter_upwards [hx.eventually_gt_atTop 1] with n hn
  dsimp
  rw [←add_div,←sub_div]
  field_simp [(log_pos hn).ne']; ring



private theorem parity_product (j : ℤ) (a b : ℝ) :
    ((-1:ℝ)^j*a)*((-1:ℝ)^j*b) = a*b := by
  rw [neg_one_zpow_eq_ite]
  split <;> ring

/-- A mark from the local bracket is an actual successive sign change of f. -/
theorem CrossingMark.changeAt {f : ℕ → ℝ} {j : ℤ} {t : ℝ} {m : ℕ}
    (h : CrossingMark f j t m) : ChangeAt f m := by
  classical
  let l := ⌊t⌋₊-1
  let s := (Finset.Ico l m).filter (fun p => (-1:ℝ)^j*f p < 0)
  have hl : l∈s := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl,h.1.1⟩,h.2.2.2.2⟩
  let p := s.max' ⟨l,hl⟩
  have hp : p ∈ s := s.max'_mem _
  obtain ⟨hpm,hneg⟩ := Finset.mem_filter.1 hp
  obtain ⟨hlp,hpm⟩ := Finset.mem_Ico.1 hpm
  refine ⟨p,hpm,?_,?_⟩
  · rw [←parity_product j]
    exact mul_neg_of_neg_of_pos hneg h.2.1
  · intro q hq
    have hmem : q ∈ Ico l m := ⟨hlp.trans hq.1.le,hq.2⟩
    have hnon : 0≤(-1:ℝ)^j*f q := by
      by_contra! hbad
      have hs : q ∈ s := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 hmem,hbad⟩
      exact (not_lt_of_ge (s.le_max' q hs)) hq.1
    have hzero := le_antisymm (h.2.2.1 q hmem) hnon
    exact (mul_eq_zero.mp hzero).resolve_left (zpow_ne_zero _ (by norm_num))

private theorem ChangeAt.eq_mark {f : ℕ → ℝ} {n m : ℕ} {j : ℤ} {t : ℝ}
    (h : ChangeAt f n) (hm : CrossingMark f j t m)
    (hn : n∈Ioc (⌊t⌋₊-1) (⌊t⌋₊+2)) : n=m := by
  obtain ⟨p,hp,hprod,hzeros⟩ := h
  have hpl : ⌊t⌋₊-1 ≤ p := by
    by_contra! hlt
    have he := hzeros _ ⟨hlt,hn.1⟩
    have hneg := hm.2.2.2.2; rw [he,mul_zero] at hneg
    exact lt_irrefl _ hneg
  rw [←parity_product j] at hprod
  rcases lt_trichotomy n m with h|h|h
  · have h₁ := hm.2.2.1 p ⟨hpl,hp.trans h⟩
    have h₂ := hm.2.2.1 n ⟨hn.1.le,h⟩
    exact False.elim ((not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h₁ h₂)) hprod)
  · exact h
  · have hmp : m ≤ p := by
      by_contra! hlt
      have he := hzeros m ⟨hlt,h⟩
      have hpos := hm.2.1; rw [he,mul_zero] at hpos
      exact lt_irrefl _ hpos
    have h₁ := hm.2.2.2.1 p ⟨hmp,hp.le.trans hn.2⟩
    have h₂ := hm.2.2.2.1 n ⟨h.le,hn.2⟩
    exact False.elim ((not_lt_of_ge (mul_nonneg h₁ h₂)) hprod)

private theorem bracket_root {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∀ᶠ n in atTop, ChangeAt f (n+1) →
      ∃ (t : ℝ) (j : ℤ), (n:ℝ)-1/4 ≤ t ∧ t ≤ (n:ℝ)+1+1/4 ∧ gaussianPhase t=j*π := by
  obtain ⟨B,_,hreg⟩ := phase_regular
  have near := wrong_sign_near_crossing hf (show 0<(1/4:ℝ) by norm_num)
  filter_upwards [near,(tendsto_add_atTop_nat 1).eventually near,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with n h₀ h₁ hn hchange
  by_cases hpos₀ : 0 < f n * sin (gaussianPhase n)
  · by_cases hpos₁ : 0 < f (n+1) * sin (gaussianPhase (n+1:ℕ))
    · obtain ⟨p,hp,hprod,hz⟩ := hchange
      have he : p=n := by
        by_contra hh
        have hf0 := hz n ⟨by omega,by omega⟩
        rw [hf0,zero_mul] at hpos₀
        exact lt_irrefl _ hpos₀
      subst p
      have hneg : sin (gaussianPhase n)*sin (gaussianPhase (n+1:ℕ)) < 0 := by
        by_contra! hbad
        have h₁ := mul_nonpos_of_nonpos_of_nonneg hprod.le hbad
        have h₂ := mul_pos hpos₀ hpos₁
        nlinarith only [h₁,h₂]
      let g := fun z => sin (gaussianPhase z)
      have hc : ContinuousOn g (Icc (n:ℝ) (n+1:ℕ)) := fun z hz =>
        continuous_sin.continuousAt.comp_continuousWithinAt (hreg z (hn.trans hz.1)).1.continuousAt.continuousWithinAt
      have hlr : (n:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast n.le_succ
      have hz : (0:ℝ) ∈ g '' Icc (n:ℝ) (n+1:ℕ) := by
        rcases mul_neg_iff.mp hneg with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact intermediate_value_Icc' hlr hc ⟨hb.le,ha.le⟩
        · exact intermediate_value_Icc hlr hc ⟨ha.le,hb.le⟩
      obtain ⟨t,ht,hts⟩ := hz
      obtain ⟨j,hj⟩ := nearest_level (gaussianPhase t)
      change sin (gaussianPhase t)=0 at hts
      rw [hts,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hj
      exact ⟨t,j,by linarith [ht.1],by push_cast at ht; linarith [ht.2],hj⟩
    · obtain ⟨t,j,ht,hj⟩ := h₁ (le_of_not_gt hpos₁)
      push_cast at ht
      exact ⟨t,j,by linarith [(abs_le.1 ht).1],by linarith [(abs_le.1 ht).2],hj⟩
  · obtain ⟨t,j,ht,hj⟩ := h₀ (le_of_not_gt hpos₀)
    exact ⟨t,j,by linarith [(abs_le.1 ht).1],by linarith [(abs_le.1 ht).2],hj⟩

/-- Every sufficiently late actual change is a predicted crossing's unique
mark. Along with the forward implication this rules out uncounted sign runs. -/
theorem change_iff_crossing_mark {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∀ᶠ n : ℕ in atTop, ChangeAt f n ↔
      ∃ (t : ℝ) (j : ℤ), gaussianPhase t=j*π ∧ CrossingMark f j t n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (bracket_root hf)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (unique_crossing_mark hf)
  filter_upwards [eventually_gt_atTop N,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max B 0+4)] with n hn hn'
  constructor
  · intro h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t,j,ht₁,ht₂,hj⟩ := hN n (by omega) h
      push_cast at hn'
      have hBt : B≤t := by linarith [le_max_left B 0]
      have ht : 0≤t := by linarith [le_max_right B 0]
      obtain ⟨m,hm,_⟩ := hB t hBt j hj
      have hfl := Nat.floor_le ht
      have hfr := Nat.lt_floor_add_one t
      have hl₀ : ⌊t⌋₊ ≤ n+1 := by
        have hlt : ⌊t⌋₊ < n+2 := by exact_mod_cast (show (⌊t⌋₊:ℝ)<n+2 by linarith)
        omega
      have hr₀ : n < ⌊t⌋₊+2 := by
        exact_mod_cast (show (n:ℝ)<(⌊t⌋₊:ℝ)+2 by linarith)
      have he := h.eq_mark hm ⟨by omega,by omega⟩
      exact ⟨t,j,hj,he ▸ hm⟩
  · rintro ⟨t,j,_,hm⟩
    exact hm.changeAt

theorem gaussianPhase_top : Tendsto gaussianPhase atTop atTop := by
  have hi : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  have hh := (tendsto_inv_nhdsGT_zero.comp hi).atTop_mul_pos
    (show 0 < 2*π by positivity) gaussianPhase_limit
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  dsimp [Function.comp_def]
  field_simp [(log_pos hx).ne',(zero_lt_one.trans hx).ne']

/-- A single integer approximation supplies actual, unique switch marks at all
sufficiently high phase levels, with the half-logarithmic run-length limit. -/
theorem has_half_log_runs {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∃ (x : ℕ → ℝ) (m : ℕ → ℕ), Tendsto x atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, gaussianPhase (x j) = (j:ℝ)*π ∧
        CrossingMark f (j:ℤ) (x j) (m j) ∧
        ∀ k, CrossingMark f (j:ℤ) (x j) k → k=m j) ∧
      Tendsto (fun j => ((m (j+1):ℝ) - (m j:ℝ))/log (m j)) atTop (𝓝 (1/2:ℝ)) := by
  classical
  obtain ⟨B,_,hm,_⟩ := phase_branch
  obtain ⟨C,_,hreg⟩ := phase_regular
  let D := max B C
  have hb : B≤D := le_max_left _ _
  have hc : C≤D := le_max_right _ _
  have hj : Tendsto (fun j : ℕ => (j:ℝ)*π) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pi_pos
  let Q (j : ℕ) (z : ℝ) := D ≤ z ∧ gaussianPhase z=(j:ℝ)*π
  have hex : ∀ᶠ j : ℕ in atTop, ∃ z, Q j z := by
    filter_upwards [hj.eventually_ge_atTop (gaussianPhase D)] with j hlow
    obtain ⟨R,hD,hR⟩ := ((eventually_ge_atTop D).and
      (gaussianPhase_top.eventually_ge_atTop ((j:ℝ)*π))).exists
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hD
      (show ContinuousOn gaussianPhase (Icc D R) from
        fun y hy => (hreg y (hc.trans hy.1)).1.continuousAt.continuousWithinAt) ⟨hlow,hR⟩
    exact ⟨z,hz.1,he⟩
  let x (j : ℕ) := if h : ∃ z, Q j z then h.choose else D
  have hQ : ∀ᶠ j in atTop, Q j (x j) := by
    filter_upwards [hex] with j h
    simpa [x,h] using h.choose_spec
  have hx : Tendsto x atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [hQ,hj.eventually_gt_atTop (gaussianPhase (max a D))] with j h hval
    have hp : max a D < x j := (hm.lt_iff_lt (hb.trans (le_max_right _ _))
      (hb.trans h.1)).mp (by rw [h.2]; exact hval)
    exact ((le_max_left a D).trans_lt hp).le
  have hnext : ∀ᶠ j : ℕ in atTop, x j < x (j+1) ∧ gaussianPhase (x (j+1))=gaussianPhase (x j)+π := by
    filter_upwards [hQ,(tendsto_add_atTop_nat 1).eventually hQ] with j h₁ h₂
    have hp : (j:ℝ)*π < ((j+1:ℕ):ℝ)*π := by push_cast; nlinarith [pi_pos]
    exact ⟨(hm.lt_iff_lt (hb.trans h₁.1) (hb.trans h₂.1)).mp (by
      rw [h₁.2,h₂.2]; exact hp), by rw [h₁.2,h₂.2]; push_cast; ring⟩
  have hu : ∀ᶠ j : ℕ in atTop, ∃! m, CrossingMark f (j:ℤ) (x j) m := by
    filter_upwards [hQ,hx.eventually (unique_crossing_mark hf)] with j hQ' h
    exact h j (by simpa using hQ'.2)
  let m (j : ℕ) := if h : ∃! m, CrossingMark f (j:ℤ) (x j) m then h.choose else 0
  have hm' : ∀ᶠ j : ℕ in atTop, CrossingMark f (j:ℤ) (x j) (m j) ∧
      ∀ k, CrossingMark f (j:ℤ) (x j) k → k=m j := by
    filter_upwards [hu] with j hj'
    simpa [m,hj'] using hj'.choose_spec
  refine ⟨x,m,hx,?_,observed_mark_gap (f := f) (j := fun n : ℕ => (n:ℤ)) hx hnext ?_⟩
  · filter_upwards [hQ,hm'] with j hq hmark using ⟨hq.2,hmark⟩
  · filter_upwards [hm',(tendsto_add_atTop_nat 1).eventually hm'] with j h₁ h₂
    exact ⟨h₁.1,by simpa using h₂.1⟩


private theorem count_one_step {f : ℕ → ℝ} {a b : ℕ} (hab : a<b) (ha : ChangeAt f a)
    (hnone : ∀ k ∈ Ioo a b, ¬ChangeAt f k) : changeCount f b = changeCount f a + 1 := by
  classical
  unfold changeCount
  have ht : Nat.count (fun k => ChangeAt f (a+1+k)) (b-(a+1)) = 0 := by
    apply Nat.count_iff_forall_not.mpr
    intro k hk
    exact hnone _ ⟨by omega,by omega⟩
  calc
    Nat.count (ChangeAt f) b = Nat.count (ChangeAt f) ((a+1)+(b-(a+1))) := by congr 1; omega
    _ = _ := by rw [Nat.count_add,ht,Nat.count_succ,ite_eq_left ha,add_zero]

private theorem no_intermediate_change {f : ℕ → ℝ} {x : ℕ → ℝ} {m : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hmark : ∀ᶠ j : ℕ in atTop, gaussianPhase (x j) = (j:ℝ)*π ∧
      CrossingMark f j (x j) (m j) ∧ ∀ k, CrossingMark f j (x j) k → k=m j)
    (hcover : ∀ᶠ n : ℕ in atTop, ChangeAt f n ↔
      ∃ (t : ℝ) (j : ℤ), gaussianPhase t=j*π ∧ CrossingMark f j t n) :
    ∀ᶠ j : ℕ in atTop, ∀ k ∈ Ioo (m j) (m (j+1)), ¬ ChangeAt f k := by
  obtain ⟨B,_,hm,hL⟩ := phase_branch
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcover
  filter_upwards [hmark,(tendsto_add_atTop_nat 1).eventually hmark,
    hx.eventually_ge_atTop (max B (N:ℝ) + 10),
    ((tendsto_add_atTop_nat 1).eventually (hx.eventually_ge_atTop (max B 0 + 10)))]
    with j hj hs hlarge hlarge'
  intro k hk hbad
  have hxj : 0 ≤ x j := by linarith [le_max_right B (N:ℝ),show 0 ≤ (N:ℝ) by positivity]
  have hxs : 0 ≤ x (j+1) := by linarith [le_max_right B 0]
  obtain ⟨ha₁,ha₂⟩ := abs_le.1 (hj.2.1.distance hxj)
  obtain ⟨hb₁,hb₂⟩ := abs_le.1 (hs.2.1.distance hxs)
  have hkle : (m j:ℝ) < k := by exact_mod_cast hk.1
  have hkri : (k:ℝ) < m (j+1) := by exact_mod_cast hk.2
  have hkN : N≤k := by exact_mod_cast (show (N:ℝ)≤k by linarith [le_max_right B (N:ℝ)])
  obtain ⟨t,v,ht,hmk⟩ := (hN k hkN).1 hbad
  have hp : 0≤t := by
    by_contra! hn
    have hk' := hmk.1.2
    rw [Nat.floor_of_nonpos hn.le] at hk'
    have : 3 ≤ k := by exact_mod_cast (show (3:ℝ)≤k by linarith [le_max_left B (N:ℝ)])
    omega
  obtain ⟨ht₁,ht₂⟩ := abs_le.1 (hmk.distance hp)
  have hBt : B≤t := by linarith [le_max_left B (N:ℝ)]
  have hB₁ : B≤x j -6 := by linarith [le_max_left B (N:ℝ)]
  have hB₂ : B≤x (j+1) := by linarith [le_max_left B 0]
  have hm₁ := hm.monotoneOn hB₁ hBt (show x j -6 ≤ t by linarith)
  have hm₂ := hm.monotoneOn hBt (show B≤x (j+1)+6 by linarith) (show t≤x (j+1)+6 by linarith)
  have hv₁ := hL (x j) (by linarith) (x j-6) hB₁
  have hv₂ := hL (x (j+1)+6) (by linarith) (x (j+1)) hB₂
  rw [show x j-(x j-6)=6 by ring,abs_of_pos (by norm_num : (0:ℝ)<6)] at hv₁
  rw [show x (j+1)+6-x (j+1)=6 by ring,abs_of_pos (by norm_num : (0:ℝ)<6)] at hv₂
  have hv₁' := (abs_le.1 hv₁).2
  have hv₂' := (abs_le.1 hv₂).2
  rw [hj.1] at hv₁'
  rw [hs.1,Nat.cast_add,Nat.cast_one] at hv₂'
  rw [ht] at hm₁ hm₂
  have hlow : (j:ℤ) - 1 < v := by
    by_contra! hfalse
    have hh : (v:ℝ) ≤ (j:ℝ)-1 := by exact_mod_cast hfalse
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le,pi_pos]
  have hhigh : v < (j:ℤ)+2 := by
    by_contra! hfalse
    have hh : (j:ℝ)+2 ≤ (v:ℝ) := by exact_mod_cast hfalse
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le,pi_pos]
  rcases (show v=(j:ℤ) ∨ v=(j:ℤ)+1 by omega) with hv|hv
  · have htx : t=x j := hm.injOn hBt (show B ≤ x j by linarith) (by rw [ht,hj.1,hv]; simp)
    have hg := hj.2.2 k (by simpa [hv,htx] using hmk)
    exact (ne_of_gt hk.1) hg
  · have htx : t=x (j+1) := hm.injOn hBt hB₂ (by rw [ht,hs.1,hv]; push_cast; ring)
    have hg := hs.2.2 k (by simpa [hv,htx] using hmk)
    exact (ne_of_lt hk.2) hg

/-- An increasing sequence of successive change marks has half-logarithmic spacing. -/
theorem successive_spacing {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, m j < m (j + 1) ∧ ChangeAt f (m j) ∧ ChangeAt f (m (j + 1)) ∧
        ∀ k ∈ Ioo (m j) (m (j + 1)), ¬ ChangeAt f k) ∧
      Tendsto (fun j => ((m (j + 1) : ℝ) - (m j : ℝ)) / log (m j)) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨x, m, hx, hmark, hgap⟩ := has_half_log_runs hf
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hmark, hx.eventually_ge_atTop ((n : ℝ) + 3)] with j hj hxj
    have hp : 0 ≤ x j := le_trans (by positivity) hxj
    exact_mod_cast (show (n : ℝ) ≤ m j by linarith [(abs_le.1 (hj.2.1.distance hp)).1])
  refine ⟨m, hm, ?_, hgap⟩
  filter_upwards [hmark, (tendsto_add_atTop_nat 1).eventually hmark,
    no_intermediate_change hx hmark (change_iff_crossing_mark hf),
    hgap.eventually (lt_mem_nhds (by norm_num : 0 < (1 / 2 : ℝ))),
    hm.eventually_gt_atTop 1] with j hj hnext hnone hpositive hmj
  have hlog := log_pos (show 1 < (m j : ℝ) by exact_mod_cast hmj)
  have hordered := sub_pos.mp ((div_pos_iff_of_pos_right hlog).mp hpositive)
  exact ⟨by exact_mod_cast hordered, hj.2.1.changeAt, hnext.2.1.changeAt, hnone⟩

/-- The error between the counted sign changes and the explicit phase divided by
π is eventually bounded independently of the index. -/
theorem changeCount_bounded {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(changeCount f n:ℝ) - gaussianPhase n/π| ≤ C := by
  classical
  obtain ⟨x,m,hx,hmark,hgap⟩ := has_half_log_runs hf
  obtain ⟨B,_,hmono,hL⟩ := phase_branch
  have hdist : ∀ᶠ j : ℕ in atTop, |(m j:ℝ)-x j| ≤ 3 := by
    filter_upwards [hmark,hx.eventually_ge_atTop 0] with j hj hp using hj.2.1.distance hp
  have hmTop : Tendsto (fun j => (m j:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hdist,hx.eventually_ge_atTop (b+3)] with j hj hp
    linarith [(abs_le.1 hj).1]
  have hinc : ∀ᶠ j in atTop, m j < m (j+1) := by
    filter_upwards [hgap.eventually (lt_mem_nhds (by norm_num : 0 < (1/2:ℝ))),
      hmTop.eventually_gt_atTop 1] with j hj hm
    have h : 0 < (m (j+1):ℝ)-(m j:ℝ) := by
      have hh := (lt_div_iff₀ (log_pos hm)).mp hj
      simpa using hh
    exact_mod_cast sub_pos.mp h
  have hnone := no_intermediate_change hx hmark (change_iff_crossing_mark hf)
  have hcount : ∀ᶠ j in atTop, changeCount f (m (j+1)) = changeCount f (m j)+1 := by
    filter_upwards [hmark,hinc,hnone] with j hj hi hn
    exact count_one_step hi hj.2.1.changeAt hn
  have hphase : ∀ᶠ j : ℕ in atTop, |gaussianPhase (m j) - (j:ℝ)*π| ≤ π := by
    filter_upwards [hdist,hmark,hmTop.eventually_ge_atTop B,hx.eventually_ge_atTop B] with j hd hj ha hb
    have h := hL (m j) ha (x j) hb
    rw [hj.1] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (by linarith [pi_pos]))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hcount.and (hphase.and (hmTop.eventually_ge_atTop B)))
  let c : ℝ := (changeCount f (m J):ℝ) - J
  have hbase (j : ℕ) (hj : J≤j) : (changeCount f (m j):ℝ)=(j:ℝ)+c := by
    induction j, hj using Nat.le_induction with
    | base => dsimp [c]; ring
    | succ j hJj ih => rw [(hJ j hJj).1,Nat.cast_add,Nat.cast_add,Nat.cast_one,ih]; ring
  refine ⟨|c|+3,?_⟩
  filter_upwards [eventually_ge_atTop (m J)] with n hn
  have hex : ∃ i : ℕ, n < m (J+i) := by
    obtain ⟨j,hj,hbig⟩ := ((eventually_ge_atTop J).and (hmTop.eventually_gt_atTop (n:ℝ))).exists
    exact ⟨j-J,by rw [Nat.add_sub_of_le hj]; exact_mod_cast hbig⟩
  let q := Nat.find hex
  have hq : n < m (J+q) := Nat.find_spec hex
  have hqp : 0<q := by
    by_contra! hh
    have hzero : q=0 := by omega
    rw [hzero,Nat.add_zero] at hq
    exact (not_lt_of_ge hn) hq
  let j := J+(q-1)
  have hJj : J≤j := Nat.le_add_right _ _
  have hjn : m j ≤ n := le_of_not_gt (Nat.find_min hex (show q-1<q by omega))
  have hjs : n < m (j+1) := by rwa [show j+1=J+q by dsimp [j]; omega]
  have ha := (hJ j hJj).2
  have hb := (hJ (j+1) (by omega)).2
  have hc₁ : (changeCount f (m j):ℝ) ≤ changeCount f n := by exact_mod_cast (Nat.count_monotone (ChangeAt f) hjn)
  have hc₂ : (changeCount f n:ℝ) ≤ changeCount f (m (j+1)) := by exact_mod_cast (Nat.count_monotone (ChangeAt f) hjs.le)
  rw [hbase j hJj] at hc₁
  rw [hbase (j+1) (by omega),Nat.cast_add,Nat.cast_one] at hc₂
  have h₁ : (m j:ℝ) ≤ n := by exact_mod_cast hjn
  have h₂ : (n:ℝ) ≤ m (j+1) := by exact_mod_cast hjs.le
  have hp₁ := hmono.monotoneOn ha.2 (ha.2.trans h₁) h₁
  have hp₂ := hmono.monotoneOn (ha.2.trans h₁) hb.2 h₂
  have hleft := (abs_le.1 ha.1).1
  have hright := (abs_le.1 hb.1).2
  push_cast at hright
  have hg₁ : (j:ℝ)-1 ≤ gaussianPhase n/π := (le_div_iff₀ pi_pos).2 (by nlinarith)
  have hg₂ : gaussianPhase n/π ≤ (j:ℝ)+2 := (div_le_iff₀ pi_pos).2 (by nlinarith)
  exact abs_le.2 ⟨by linarith [neg_le_abs c],by linarith [le_abs_self c]⟩

/-- The true sign-change count satisfies S(N) log N / N → 2. -/
theorem changeCount_limit {f A : ℕ → ℝ} (hf : IntegerSineEstimate f A) :
    Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ) * (changeCount f n:ℝ)) atTop (𝓝 2) := by
  obtain ⟨C,hC⟩ := changeCount_bounded hf
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have herr : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ) * ((changeCount f n:ℝ)-gaussianPhase n/π))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsmall.mul_const (-C))
      (by simpa using hsmall.mul_const C)
    · filter_upwards [hC,hn.eventually_gt_atTop 1] with n hh hp
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (abs_le.1 hh).1
        (div_nonneg (log_pos hp).le (zero_lt_one.trans hp).le)
    · filter_upwards [hC,hn.eventually_gt_atTop 1] with n hh hp
      exact mul_le_mul_of_nonneg_left (abs_le.1 hh).2 (div_nonneg (log_pos hp).le (zero_lt_one.trans hp).le)
  have hx := (gaussianPhase_limit.comp hn).div_const π
  rw [mul_div_cancel_right₀ _ pi_ne_zero] at hx
  have h := hx.add herr
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  dsimp [Function.comp_def]
  ring

end KnuthGould.Saddle
end
