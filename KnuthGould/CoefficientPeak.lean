module

public import KnuthGould.MassRate
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Individual terms of a nonnegative series

Comparison at nearby radii controls the largest term and the tails outside
a finite index interval. The largest signed term retains the full logarithmic
rate of its generating function at the Bell scale. -/

@[expose] public section
namespace KnuthGould.CoefficientPeak
open Filter Real Set
open scoped Topology
noncomputable section

/-- A finite-window test. If neither geometrically bounded tail nor a proposed
pointwise comparison in the middle can account for the total, the comparison
fails at a specific index between the two cutoffs. -/
theorem finite_window {a b : ℕ → ℝ} {x r y A B H L U : ℝ} {l u : ℕ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hx : 0 < x) (hxr : x ≤ r) (hry : r ≤ y)
    (hlow : HasSum (fun n => a n*x^n) L) (hmid : HasSum (fun n => a n*r^n) H)
    (hhigh : HasSum (fun n => a n*y^n) U) (hbench : HasSum b B)
    (hA : 0 ≤ A)
    (h : (r/x)^l * L + A * B + (r/y)^u * U < H) :
    ∃ n, l ≤ n ∧ n ≤ u ∧ A*b n < a n*r^n := by
  by_contra! hn
  have hr := hx.trans_le hxr
  have hy := hr.trans_le hry
  have h₁ := hlow.mul_left ((r/x)^l)
  have h₂ := hbench.mul_left A
  have h₃ := hhigh.mul_left ((r/y)^u)
  have hsum := (h₁.add h₂).add h₃
  apply (not_le.mpr h)
  rw [← hmid.tsum_eq, ← hsum.tsum_eq]
  apply hmid.summable.tsum_le_tsum _ hsum.summable
  intro n
  have h₁n : 0 ≤ (r/x)^l*(a n*x^n) := by positivity [ha n]
  have h₂n := mul_nonneg hA (hb n)
  have h₃n : 0 ≤ (r/y)^u*(a n*y^n) := by positivity [ha n]
  by_cases hnl : n < l
  · have hp := pow_le_pow_right₀ ((one_le_div hx).2 hxr) hnl.le
    have he : (r/x)^n*(a n*x^n) = a n*r^n := by rw [div_pow]; field_simp
    linarith [he, mul_le_mul_of_nonneg_right hp (mul_nonneg (ha n) (pow_nonneg hx.le n))]
  by_cases hnu : u < n
  · have hp := pow_le_pow_of_le_one (div_nonneg hr.le hy.le) ((div_le_one hy).2 hry) hnu.le
    have he : (r/y)^n*(a n*y^n) = a n*r^n := by rw [div_pow]; field_simp
    linarith [he, mul_le_mul_of_nonneg_right hp (mul_nonneg (ha n) (pow_nonneg hy.le n))]
  linarith [hn n (le_of_not_gt hnl) (le_of_not_gt hnu)]

/-- Supremum of the individual weighted terms. -/
def peak (a : ℕ → ℝ) (r : ℝ) := sSup (range (fun n => a n*r^n))

private theorem term_bound {a : ℕ → ℝ} {r H : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r)
    (h : HasSum (fun n => a n*r^n) H) (n : ℕ) : a n*r^n ≤ H := by
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n (fun i _ => mul_nonneg (ha i) (pow_nonneg hr i))

theorem term_le_peak {a : ℕ → ℝ} {r H : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r)
    (h : HasSum (fun n => a n*r^n) H) (n : ℕ) : a n*r^n ≤ peak a r := by
  exact le_csSup ⟨H,fun _ ⟨i,hi⟩ => hi ▸ term_bound ha hr h i⟩ (mem_range_self n)

theorem peak_le_sum {a : ℕ → ℝ} {r H : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r)
    (h : HasSum (fun n => a n*r^n) H) : peak a r ≤ H :=
  csSup_le (range_nonempty _) (fun _ ⟨i,hi⟩ => hi ▸ term_bound ha hr h i)

/-- The geometric multiplier converts the total at a smaller radius into
a lower bound on one term's supremum at the larger radius. -/
theorem sum_le_peak_geometric {a : ℕ → ℝ} {x r X R : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hx : 0 ≤ x) (hxr : x < r) (hsx : HasSum (fun n => a n*x^n) X)
    (hsr : HasSum (fun n => a n*r^n) R) : X ≤ peak a r * (1-x/r)⁻¹ := by
  have hr := hx.trans_lt hxr
  have hs := (hasSum_geometric_of_lt_one (div_nonneg hx hr.le) ((div_lt_one hr).2 hxr)).mul_left (peak a r)
  rw [← hsx.tsum_eq, ← hs.tsum_eq]
  apply hsx.summable.tsum_le_tsum _ hs.summable
  intro n
  calc
    a n*x^n = (a n*r^n)*(x/r)^n := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (term_le_peak ha hr.le hsr n) (by positivity)

private def inner (r : ℝ) := r - r⁻¹^2

private theorem inner_top : Tendsto inner atTop atTop := by
  have h : Tendsto (fun r : ℝ => r⁻¹^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+1),h.eventually_lt_const zero_lt_one] with r hr hq
  dsimp [inner]; linarith

private theorem radius_ratio : Tendsto (fun r => r / inner r) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 3)
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using h.inv₀ (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [inner]
  field_simp [hr.ne']

private theorem movement : Tendsto (fun r : ℝ => r*(exp (-r⁻¹^2)-1)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun r : ℝ => -r⁻¹) (h:=fun _ => 0)
    (by simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).neg) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-r⁻¹^2)) hr.le
    have h : r*r⁻¹^2 = r⁻¹ := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))

private theorem log_penalty : Tendsto (fun r : ℝ => r / exp r * (3*log r)) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => 0)
    (h:=fun r : ℝ => 3 * (r^2*exp (-r))) tendsto_const_nhds (by simpa using ht)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    positivity [Real.log_nonneg hr]
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [Real.exp_neg]
    have hx := mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith : 0 ≤ r)) (show 0 ≤ 3*r/exp r by positivity)
    simp only [div_eq_mul_inv] at hx ⊢
    linarith

/-- Transfer of the full second-order Bell-scale rate from a nonnegative
series to its largest individual weighted coefficient. -/
theorem peak_rate {a : ℕ → ℝ} {H : ℝ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ r, 0 ≤ r → HasSum (fun n => a n*r^n) (H r))
    (hp : ∀ᶠ r in atTop, 0 < H r)
    (h : Tendsto (MassRate.logRelative H) atTop (𝓝 c)) :
    Tendsto (MassRate.logRelative (peak a)) atTop (𝓝 c) := by
  have hsmall : Tendsto (fun r : ℝ => exp (-r⁻¹^2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp (((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).neg)
  have hh := (((h.comp inner_top).mul (radius_ratio.mul hsmall)).add movement).sub log_penalty
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hh) h
  · filter_upwards [eventually_gt_atTop (1:ℝ), inner_top.eventually_gt_atTop 0,
      inner_top.eventually hp] with r hr hir hHp
    have hrp : 0 < r := by linarith
    have hir' : inner r < r := sub_lt_self _ (sq_pos_of_pos (inv_pos.mpr hrp))
    have hsum := sum_le_peak_geometric ha hir.le hir' (hs _ hir.le) (hs _ hrp.le)
    have hgid : (1-inner r/r)⁻¹ = r^3 := by unfold inner; field_simp [hrp.ne']; ring
    rw [hgid] at hsum
    have hpos : 0 < peak a r := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (pow_pos hrp 3).le]
    have hlog := Real.log_le_log hHp hsum
    rw [Real.log_mul hpos.ne' (pow_pos hrp 3).ne', Real.log_pow] at hlog
    dsimp only [Function.comp_def, MassRate.logRelative]
    have he : exp (inner r) = exp r * exp (-r⁻¹^2) := by simp [inner,sub_eq_add_neg,Real.exp_add]
    have hlog' := mul_le_mul_of_nonneg_left hlog (div_nonneg hrp.le (exp_pos r).le)
    rw [he]
    field_simp [hir.ne',Real.exp_ne_zero] at hlog' ⊢
    norm_num at hlog'
    linarith only [hlog']
  · filter_upwards [eventually_gt_atTop (1:ℝ), hp, inner_top.eventually_gt_atTop 0,
      inner_top.eventually hp] with r hr hpos hir hHp
    have hrp : 0 < r := by linarith
    have hsum := sum_le_peak_geometric ha hir.le
      (show inner r < r from sub_lt_self _ (sq_pos_of_pos (inv_pos.mpr hrp))) (hs _ hir.le) (hs _ hrp.le)
    have hf : 0 < (1-inner r/r)⁻¹ := by
      apply inv_pos.mpr; apply sub_pos.mpr; exact (div_lt_one hrp).2 (sub_lt_self _ (sq_pos_of_pos (inv_pos.mpr hrp)))
    have hpk : 0 < peak a r := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn hf.le]
    apply mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log hpk (peak_le_sum ha hrp.le (hs _ hrp.le))) _) (div_nonneg hrp.le (exp_pos _).le)

/-- The largest term is attained because the summable terms tend to zero. -/
theorem exists_peak {a : ℕ → ℝ} {r H : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r)
    (hs : HasSum (fun n => a n*r^n) H) : ∃ n, a n*r^n = peak a r := by
  let f := fun n => a n*r^n
  by_cases hp : 0 < peak a r
  · obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (range_nonempty f) hp
    have ht := hs.summable.tendsto_atTop_zero
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hj)
    let S := Finset.range (max j N + 1)
    have hjS : j ∈ S := Finset.mem_range.mpr (by omega)
    obtain ⟨m,hm,hmax⟩ := S.exists_max_image f ⟨j,hjS⟩
    refine ⟨m, (term_le_peak ha hr hs m).antisymm (csSup_le (range_nonempty f) ?_)⟩
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ S
    · exact hmax i hi
    · have hiN : N ≤ i := by
        have hni : ¬ i < max j N + 1 := fun h => hi (Finset.mem_range.mpr h)
        omega
      exact (hN i hiN).le.trans (hmax j hjS)
  · exact ⟨0, (term_le_peak ha hr hs 0).antisymm
      ((le_of_not_gt hp).trans (mul_nonneg (ha 0) (pow_nonneg hr _)))⟩

/-- Choose a largest weighted coefficient. Ties can be resolved arbitrarily. -/
def index (a : ℕ → ℝ) (r : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, a n*r^n = peak a r then h.choose else 0

theorem index_spec {a : ℕ → ℝ} {r H : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r)
    (hs : HasSum (fun n => a n*r^n) H) : a (index a r)*r^(index a r) = peak a r := by
  simpa only [index, dite_eq_left (exists_peak ha hr hs)] using (exists_peak ha hr hs).choose_spec

/-- The first-order logarithmic rate follows from any finite Bell-scale second-order limit. -/
theorem first_order {H : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (MassRate.logRelative H) atTop (𝓝 c)) :
    Tendsto (fun r => log (H r)/exp r) atTop (𝓝 1) := by
  have h₁ := h.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h₂ : Tendsto (fun r : ℝ => (exp r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using (h₁.add_const 1).sub h₂).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [MassRate.logRelative]
  field_simp [hr.ne',Real.exp_ne_zero]
  ring

private def tilted (t r : ℝ) := r*exp (t/r)

private theorem tilt_shift {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun r : ℝ => tilted t r-r) atTop (𝓝 t) := by
  have h₀ : Tendsto (fun r : ℝ => t/r) atTop (𝓝 0) :=
    by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul t
  have hn : Tendsto (fun r : ℝ => t/r) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h₀, by filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr; exact div_ne_zero ht hr.ne'⟩
  have hsl := (Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hn
  have h1 : Tendsto (fun r : ℝ => (t/r)⁻¹*(exp (t/r)-1)) atTop (𝓝 1) := by
    simpa [Function.comp_def,smul_eq_mul] using hsl
  apply (show Tendsto _ _ (𝓝 t) by simpa using h1.const_mul t).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [tilted]
  field_simp [ht,hr.ne']

private theorem tilted_top {t : ℝ} (ht : t ≠ 0) : Tendsto (tilted t) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b-t+1),(tilt_shift ht).eventually_const_lt (by linarith : t-1 < t)] with r hr hshift
  linarith

private theorem slope_limit {H : ℝ → ℝ} {a : ℕ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hh : Tendsto (fun r => log (H r)/exp r) atTop (𝓝 1))
    (hp : Tendsto (fun r => log (peak a r)/exp r) atTop (𝓝 1)) :
    Tendsto (fun r => (log (H (tilted t r)) - log (peak a r)) / (t*exp r))
      atTop (𝓝 ((exp t-1)/t)) := by
  have h₁ := (hh.comp (tilted_top ht)).mul ((Real.continuous_exp.tendsto _).comp (tilt_shift ht))
  apply (show Tendsto _ _ (𝓝 ((exp t-1)/t)) by simpa using (h₁.sub hp).div_const t).congr
  intro r
  simp only [Real.exp_sub]
  field_simp [ht,Real.exp_ne_zero]

private theorem slope_comparison {a : ℕ → ℝ} {H : ℝ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ r, 0 ≤ r → HasSum (fun n => a n*r^n) (H r)) {r : ℝ} (hr : 0 < r)
    (hpk : 0 < peak a r) (t : ℝ) :
    (index a r:ℝ)*t/r ≤ log (H (tilted t r)) - log (peak a r) := by
  let n := index a r
  have he : a n*(tilted t r)^n = peak a r * exp ((n:ℝ)*t/r) := by
    change a n*(r*exp (t/r))^n = _
    rw [mul_pow,← mul_assoc, index_spec ha hr.le (hs _ hr.le)]
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have h := term_bound ha (r:=tilted t r) (by unfold tilted; positivity) (hs _ (by unfold tilted; positivity)) n
  rw [he] at h
  have hl := Real.log_le_log (mul_pos hpk (exp_pos _)) h
  rw [Real.log_mul hpk.ne' (exp_pos _).ne',Real.log_exp] at hl
  linarith

/-- The index of any selected largest term is on the Bell saddle scale. -/
theorem index_limit {a : ℕ → ℝ} {H : ℝ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ r, 0 ≤ r → HasSum (fun n => a n*r^n) (H r))
    (hpos : ∀ᶠ r in atTop, 0 < H r)
    (h : Tendsto (MassRate.logRelative H) atTop (𝓝 c)) :
    Tendsto (fun r => (index a r:ℝ)/(r*exp r)) atTop (𝓝 1) := by
  have hh := first_order h
  have hp := first_order (peak_rate ha hs hpos h)
  have hp₀ : ∀ᶠ r in atTop, 0 < peak a r := by
    filter_upwards [eventually_gt_atTop (0:ℝ), hp.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with r hr hpk
    have hn : 0 ≤ peak a r := (mul_nonneg (ha 0) (pow_nonneg hr.le _)).trans (term_le_peak ha hr.le (hs _ hr.le) 0)
    by_contra! hh'
    rw [le_antisymm hh' hn,Real.log_zero,zero_div] at hpk
    exact lt_irrefl _ hpk
  have sl : Tendsto (fun t : ℝ => (exp t-1)/t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul,smul_eq_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  apply tendsto_order.2
  constructor
  · intro b hb
    have hes := (sl.mono_left (nhdsLT_le_nhdsNE 0)).eventually_const_lt hb
    have hside : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t,hneg,hb'⟩ := (hside.and hes).exists
    have ht : t < 0 := hneg
    have hsl := (slope_limit ht.ne hh hp).eventually_const_lt hb'
    filter_upwards [hsl,hp₀,eventually_gt_atTop (0:ℝ)] with r hslog hpk hr
    apply hslog.trans_le
    have hc := slope_comparison ha hs hr hpk t
    apply (div_le_iff_of_neg (mul_neg_of_neg_of_pos ht (exp_pos r))).2
    convert hc using 1
    field_simp [hr.ne',Real.exp_ne_zero]
  · intro b hb
    have hes := (sl.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const hb
    have hside : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,hpos',hb'⟩ := (hside.and hes).exists
    have ht : 0 < t := hpos'
    have hsl := (slope_limit ht.ne' hh hp).eventually_lt_const hb'
    filter_upwards [hsl,hp₀,eventually_gt_atTop (0:ℝ)] with r hslog hpk hr
    apply lt_of_le_of_lt _ hslog
    apply (le_div_iff₀ (mul_pos ht (exp_pos r))).2
    convert slope_comparison ha hs hr hpk t using 1
    field_simp [hr.ne',Real.exp_ne_zero]


/-- Conversion to the usual scalar normalization at indices on the Bell saddle scale. -/
theorem scalar_scale {m : ℝ → ℕ}
    (hm : Tendsto (fun r => (m r : ℝ)/(r*exp r)) atTop (𝓝 1)) :
    Tendsto (fun r => ((log (m r : ℝ))^2/(m r:ℝ)) / (r/exp r)) atTop (𝓝 1) := by
  let q := fun r : ℝ => (m r : ℝ)/(r*exp r)
  have hq : ∀ᶠ r in atTop, 0 < q r := hm.eventually_const_lt (by norm_num : (0:ℝ)<1)
  have hlog : Tendsto (fun r => log (q r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hm
  have hlr : Tendsto (fun r : ℝ => log r/r) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogm : Tendsto (fun r => log (m r : ℝ)/r) atTop (𝓝 1) := by
    have hh := ((hlog.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).add hlr).add_const 1
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using hh).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hq] with r hr hp
    have he : (m r : ℝ) = q r * (r*exp r) := by dsimp [q]; field_simp
    rw [he,Real.log_mul hp.ne' (mul_pos hr (exp_pos r)).ne', Real.log_mul hr.ne' (exp_pos r).ne', Real.log_exp]
    field_simp [hr.ne']
    ring
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using (hlogm.pow 2).div hm one_ne_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), hq] with r hr hp
  have hmp : 0 < (m r : ℝ) := (div_pos_iff_of_pos_right (mul_pos hr (exp_pos r))).mp hp
  change ((log (m r : ℝ)/r)^2 / ((m r : ℝ)/(r*exp r))) = _
  field_simp [hr.ne', hmp.ne',Real.exp_ne_zero]

/-- Largest-term indices on this scale tend to infinity. -/
theorem index_top_of_scale {m : ℝ → ℕ}
    (hm : Tendsto (fun r => (m r : ℝ)/(r*exp r)) atTop (𝓝 1)) :
    Tendsto m atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_gt_atTop ((N:ℝ)+1),Real.tendsto_exp_atTop.eventually_ge_atTop 2,
    hm.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with r hr he hq
  have hrp : 0 < r := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hn := (lt_div_iff₀ (mul_pos hrp (exp_pos r))).1 hq
  have hle : (N:ℝ) ≤ m r := by nlinarith [mul_nonneg hrp.le (sub_nonneg.mpr he)]
  exact_mod_cast hle


/-- A positive comparison sequence whose weighted terms are bounded by the
Bell generating function converts the peak rate into scalar subsequences. -/
theorem scalar_index_eventually {a B : ℕ → ℝ} {H : ℝ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ r, 0 ≤ r → HasSum (fun n => a n*r^n) (H r))
    (hpos : ∀ᶠ r in atTop, 0 < H r) (h : Tendsto (MassRate.logRelative H) atTop (𝓝 c))
    (hB : ∀ n, 0 < B n) (hb : ∀ n (r : ℝ), 0 < r → B n*r^n ≤ exp (exp r - 1))
    {b : ℝ} (hc : b < c) :
    ∀ᶠ r in atTop, let n := index a r
                  0 < a n ∧ b < (log (n:ℝ))^2/n * log (a n/B n) := by
  let m := index a
  have hi := index_limit ha hs hpos h
  have hp := peak_rate ha hs hpos h
  have hw := (scalar_scale hi).mul hp
  have hevent := (show Tendsto _ _ (𝓝 c) by simpa using hw).eventually_const_lt hc
  have hlogpos := (first_order hp).eventually_const_lt (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0:ℝ), hlogpos, hevent] with r hr hl hex
  let n := m r
  have hspeak : a n * r^n = peak a r := index_spec ha hr.le (hs _ hr.le)
  have hn : 0 < peak a r := by
    have hnon : 0 ≤ peak a r := hspeak ▸ mul_nonneg (ha n) (pow_nonneg hr.le _)
    by_contra! hnp
    rw [le_antisymm hnp hnon,Real.log_zero,zero_div] at hl
    exact lt_irrefl _ hl
  have hap : 0 < a n := pos_of_mul_pos_left (hspeak.symm ▸ hn) (pow_nonneg hr.le n)
  have hcomp : peak a r ≤ a n/B n * exp (exp r-1) := by
    calc
      _ = a n/B n*(B n*r^n) := by rw [← hspeak]; field_simp [(hB n).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb n r hr) (div_nonneg hap.le (hB n).le)
  have hlog := Real.log_le_log hn hcomp
  rw [Real.log_mul (div_pos hap (hB n)).ne' (exp_pos _).ne',Real.log_exp] at hlog
  have hscale : 0 ≤ (log (n:ℝ))^2/n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hap,?_⟩
  change b < (((log (n:ℝ))^2/n)/(r/exp r)) * (r/exp r*(log (peak a r)-(exp r-1))) at hex
  have hcancel : (((log (n:ℝ))^2/n)/(r/exp r)) * (r/exp r*(log (peak a r)-(exp r-1))) =
      (log (n:ℝ))^2/n * (log (peak a r)-(exp r-1)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (div_ne_zero hr.ne' (Real.exp_ne_zero r))]
  rw [hcancel] at hex
  exact hex.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hscale)


end
end KnuthGould.CoefficientPeak
