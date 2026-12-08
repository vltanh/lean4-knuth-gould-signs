module

public import GouldRunTransfer
public import Mathlib.Data.Nat.Count

/-! The actual first-column sign count under the leading integer estimate. -/
@[expose] public section
open Filter Set Real
open scoped Topology
noncomputable section
namespace KnuthGould.Saddle

/-- Number of changes at indices strictly below N, after deleting zeros. -/
def changeCount (f : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical exact Nat.count (ChangeAt f) N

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
    _ = _ := by rw [Nat.count_add,ht,Nat.count_succ,if_pos ha,add_zero]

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
  have hxj : 0 ≤ x j := by linarith [le_max_right B (N:ℝ),Nat.cast_nonneg N]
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
    have : 3 ≤ k := by exact_mod_cast (show (3:ℝ)≤k by linarith)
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
  · have htx : t=x j := hm.injOn hBt (by linarith) (by rw [ht,hj.1,hv]; simp)
    have hg := hj.2.2 k (by simpa [hv,htx] using hmk)
    omega
  · have htx : t=x (j+1) := hm.injOn hBt hB₂ (by rw [ht,hs.1,hv]; push_cast; ring)
    have hg := hs.2.2 k (by simpa [hv,htx] using hmk)
    omega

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
    have h := pos_of_div_pos_right hj (log_pos hm).le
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
  have hqp : 0<q := by by_contra! hh; have eq : q=0 := by omega; simp [eq] at hq; omega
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
      exact mul_le_mul_of_nonneg_left (abs_le.1 hh).1 (div_nonneg (log_pos hp).le (zero_lt_one.trans hp).le)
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
