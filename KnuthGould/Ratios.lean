module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Quantitative isolation of the Gould threshold

`m` counts rows after row 2. Columns `k = 0, …, m+1` run from right to left.
The left endpoint of this indexing is the seed, and `headRatio` is Knuth's
first-column ratio. All cells and the unique parameter arise from the recurrence.
-/

@[expose] public section

noncomputable section

namespace GouldThreshold

/-- The seed and successive partial sums of a column function. -/
def scan (f : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => scan f s k + f k

/-- Row 2 starts with rightmost value `a` and first-column value `b`. -/
def triangle (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then a else b
  | m + 1, k => scan (triangle a b m) (triangle a b m (m+1)) k

abbrev A := triangle 1 1
abbrev B := triangle 1 2

/-- A column belongs to the mathematical row exactly when `k ≤ m+1`. -/
def ratio (m k : ℕ) : ℝ := A m k / B m k

def headRatio (m : ℕ) : ℝ := ratio m (m+1)

private theorem scan_ge {f : ℕ → ℝ} {s : ℝ} (k : ℕ)
    (hf : ∀ j < k, 0 ≤ f j) : s ≤ scan f s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change s ≤ scan f s k + f k
    have h := ih (fun j hj => hf j (by omega))
    have h' := hf k (by omega)
    linarith

private theorem scan_mono {f : ℕ → ℝ} {s : ℝ} (hf : ∀ j, 0 ≤ f j) :
    Monotone (scan f s) := by
  apply monotone_nat_of_le_succ
  intro k
  change scan f s k ≤ scan f s k + f k
  linarith [hf k]

theorem denom_pos (m k : ℕ) : 0 < B m k := by
  induction m generalizing k with
  | zero => simp only [B, triangle]; split <;> norm_num
  | succ m ih =>
    exact lt_of_lt_of_le (ih (m+1)) (scan_ge k (fun j _ => (ih j).le))

private theorem denom_mono (m : ℕ) : Monotone (B m) := by
  cases m with
  | zero =>
    intro i j hij
    simp only [B, triangle]; split <;> split <;> norm_num; omega
  | succ m => exact scan_mono (fun j => (denom_pos m j).le)

private theorem scan_bound {f : ℕ → ℝ} {s : ℝ} (k : ℕ)
    (hf : ∀ j < k, f j ≤ s) : scan f s k ≤ ((k:ℝ)+1)*s := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    change scan f s k + f k ≤ (((k+1:ℕ):ℝ)+1)*s
    push_cast
    have h := ih (fun j hj => hf j (by omega))
    nlinarith [hf k (by omega)]

private theorem denom_bound (m k : ℕ) (hk : k ≤ m+2) :
    B (m+1) k ≤ ((m:ℝ)+3)*B m (m+1) := by
  have h := scan_bound (f := B m) (s := B m (m+1)) k
    (fun j hj => denom_mono m (by omega))
  have hkm : (k:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hk
  have hs := denom_pos m (m+1)
  change scan (B m) (B m (m+1)) k ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hkm) hs.le]

/-- The recurrence is linear in its boundary values. -/
theorem residual_eq (t : ℝ) (m k : ℕ) :
    triangle (1-t) (1-2*t) m k = A m k - t * B m k := by
  induction m generalizing k with
  | zero => simp only [triangle, A, B]; split <;> ring
  | succ m ih =>
    induction k with
    | zero => exact ih (m+1)
    | succ k hk =>
      change triangle _ _ (m+1) k + triangle _ _ m k =
        A (m+1) k + A m k - t * (B (m+1) k + B m k)
      rw [hk, ih]; ring

private theorem next_bounds (m : ℕ) (l u : ℝ)
    (h : ∀ k ≤ m+1, l ≤ ratio m k ∧ ratio m k ≤ u) (k : ℕ) (hk : k ≤ m+2) :
    (headRatio m + ((m:ℝ)+2)*l)/((m:ℝ)+3) ≤ ratio (m+1) k ∧
    ratio (m+1) k ≤ (headRatio m + ((m:ℝ)+2)*u)/((m:ℝ)+3) := by
  have old (j : ℕ) (hj : j ≤ m+1) : l * B m j ≤ A m j ∧ A m j ≤ u * B m j :=
    ⟨(le_div_iff₀ (denom_pos m j)).mp (h j hj).1,
      (div_le_iff₀ (denom_pos m j)).mp (h j hj).2⟩
  have cum (i : ℕ) (hi : i ≤ m+2) :
      A m (m+1) - l * B m (m+1) ≤ A (m+1) i - l * B (m+1) i ∧
      u * B m (m+1) - A m (m+1) ≤ u * B (m+1) i - A (m+1) i := by
    induction i with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ i ih =>
      change _ ≤ (A (m+1) i + A m i) - l * (B (m+1) i + B m i) ∧
        _ ≤ u * (B (m+1) i + B m i) - (A (m+1) i + A m i)
      obtain ⟨il,iu⟩ := ih (by omega)
      obtain ⟨jl,ju⟩ := old i (by omega)
      constructor <;> nlinarith
  have hb := denom_bound m k hk
  have hp : 0 < (m:ℝ)+3 := by positivity
  have hlo := (h (m+1) le_rfl).1
  have hhi := (h (m+1) le_rfl).2
  change l ≤ headRatio m at hlo
  change headRatio m ≤ u at hhi
  have id : headRatio m * B m (m+1) = A m (m+1) := div_mul_cancel₀ _ (denom_pos _ _).ne'
  obtain ⟨cl,cu⟩ := cum k hk
  constructor
  · apply (le_div_iff₀ (denom_pos (m+1) k)).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hlo),
      mul_nonneg (sub_nonneg.mpr cl) hp.le]
  · apply (div_le_iff₀ (denom_pos (m+1) k)).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hhi),
      mul_nonneg (sub_nonneg.mpr cu) hp.le]

/-- Constructive nested bounds seeded at the extremal ratios of row 2. -/
noncomputable def bound (x : ℝ) : ℕ → ℝ
  | 0 => x
  | m+1 => (headRatio m + ((m:ℝ)+2)*bound x m)/((m:ℝ)+3)

abbrev lo := bound (1/2)
abbrev hi := bound 1

theorem ratio_mem (m k : ℕ) (hk : k ≤ m+1) : lo m ≤ ratio m k ∧ ratio m k ≤ hi m := by
  induction m generalizing k with
  | zero => simp only [lo, hi, bound, ratio, A, B, triangle]; split <;> norm_num
  | succ m ih => exact next_bounds m _ _ ih k hk

theorem width (m : ℕ) : hi m - lo m = 1/((m:ℝ)+2) := by
  induction m with
  | zero => norm_num [hi, lo, bound]
  | succ m ih =>
    change (_ + ((m:ℝ)+2)*hi m)/((m:ℝ)+3) - (_ + ((m:ℝ)+2)*lo m)/((m:ℝ)+3) = _
    push_cast
    have hp : (m:ℝ)+2 ≠ 0 := by positivity
    have hq : (m:ℝ)+3 ≠ 0 := by positivity
    have id := (eq_div_iff hp).mp ih
    rw [show (m:ℝ)+1+2 = (m:ℝ)+3 by ring]
    field_simp; nlinarith

private theorem monotone_bounds : Monotone lo ∧ Antitone hi := by
  constructor
  · apply monotone_nat_of_le_succ
    intro m
    change lo m ≤ (_ + ((m:ℝ)+2)*lo m)/((m:ℝ)+3)
    apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)+3)).2
    have h : lo m ≤ headRatio m := (ratio_mem m (m+1) le_rfl).1
    nlinarith
  · apply antitone_nat_of_succ_le
    intro m
    change (_ + ((m:ℝ)+2)*hi m)/((m:ℝ)+3) ≤ hi m
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+3)).2
    have h : headRatio m ≤ hi m := (ratio_mem m (m+1) le_rfl).2
    nlinarith

private theorem cross_bounds (i j : ℕ) : lo i ≤ hi j := by
  let k := max i j
  exact (monotone_bounds.1 (le_max_left i j)).trans
    (((ratio_mem k 0 (by omega)).1.trans (ratio_mem k 0 (by omega)).2).trans
      (monotone_bounds.2 (le_max_right i j)))

/-- The threshold is defined solely by the two integer-seeded triangles. -/
noncomputable def critical : ℝ := sSup (Set.range lo)

theorem critical_mem (m : ℕ) : lo m ≤ critical ∧ critical ≤ hi m := by
  have hb : BddAbove (Set.range lo) := ⟨hi 0, by rintro _ ⟨i,rfl⟩; exact cross_bounds i 0⟩
  constructor
  · exact le_csSup hb ⟨m,rfl⟩
  · apply csSup_le (Set.range_nonempty lo)
    rintro _ ⟨i,rfl⟩; exact cross_bounds i m

/-- Uniform, effective convergence across the full row. -/
theorem uniform_error (m k : ℕ) (hk : k ≤ m+1) :
    |ratio m k - critical| ≤ 1/((m:ℝ)+2) := by
  obtain ⟨a,b⟩ := ratio_mem m k hk
  obtain ⟨c,d⟩ := critical_mem m
  rw [← width m, abs_le]; constructor <;> linarith

/-- Any closed interval containing a full row contains all later rows. -/
theorem future_mem {m : ℕ} {l u : ℝ}
    (h : ∀ k ≤ m+1, l ≤ ratio m k ∧ ratio m k ≤ u) (d k : ℕ) (hk : k ≤ m+d+1) :
    l ≤ ratio (m+d) k ∧ ratio (m+d) k ≤ u := by
  induction d generalizing k with
  | zero => exact h k hk
  | succ d ih =>
    let j := m+d
    obtain ⟨lc,uc⟩ := next_bounds j l u ih k hk
    obtain ⟨lh,uh⟩ := ih (j+1) le_rfl
    change l ≤ headRatio j at lh
    change headRatio j ≤ u at uh
    constructor
    · apply le_trans _ lc
      apply (le_div_iff₀ (by positivity : 0 < (j:ℝ)+3)).2
      nlinarith
    · apply le_trans uc
      apply (div_le_iff₀ (by positivity : 0 < (j:ℝ)+3)).2
      nlinarith

private theorem rate_small (ε : ℝ) (he : 0 < ε) (m : ℕ) :
    ∃ d : ℕ, 1 / (((m+d:ℕ):ℝ)+2) < ε := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1/ε)
  refine ⟨d, (div_lt_iff₀ (by positivity)).2 ?_⟩
  have hd' := (div_lt_iff₀ he).mp hd
  push_cast
  have hm : 0 ≤ (m:ℝ) := by positivity
  nlinarith [mul_nonneg hm he.le]

/-- Every finite-row enclosure is a rigorous enclosure for the limit. -/
theorem enclosure {m : ℕ} {l u : ℝ}
    (h : ∀ k ≤ m+1, l ≤ ratio m k ∧ ratio m k ≤ u) : l ≤ critical ∧ critical ≤ u := by
  constructor
  · by_contra! hn
    obtain ⟨d,hd⟩ := rate_small (l-critical) (sub_pos.mpr hn) m
    have b := (abs_le.mp (uniform_error (m+d) 0 (by omega))).2
    have g := (future_mem h d 0 (by omega)).1
    linarith
  · by_contra! hn
    obtain ⟨d,hd⟩ := rate_small (critical-u) (sub_pos.mpr hn) m
    have b := (abs_le.mp (uniform_error (m+d) 0 (by omega))).1
    have g := (future_mem h d 0 (by omega)).2
    linarith

/-- Differencing a zero row forces the preceding row to be zero. -/
private theorem nonflat (m : ℕ) (t : ℝ) :
    ∃ k ≤ m+1, triangle (1-t) (1-2*t) m k ≠ 0 := by
  by_contra! h
  induction m with
  | zero =>
    have a := h 0 (by decide)
    have b := h 1 (by decide)
    simp [triangle] at a b
    linarith
  | succ m ih =>
    apply ih
    intro k hk
    have a := h k (by omega)
    have b := h (k+1) (by omega)
    change triangle _ _ (m+1) k + triangle _ _ m k = 0 at b
    linarith

private theorem scan_pos {f : ℕ → ℝ} {s : ℝ} {k : ℕ} (hs : 0 ≤ s)
    (hn : ∀ i < k, 0 ≤ f i) (hp : ∃ i < k, 0 < f i) : 0 < scan f s k := by
  induction k with
  | zero => obtain ⟨i, hi, _⟩ := hp; omega
  | succ k ih =>
    obtain ⟨i, hi, hp⟩ := hp
    change 0 < scan f s k + f k
    by_cases hik : i = k
    · subst i
      exact add_pos_of_nonneg_of_pos (hs.trans (scan_ge k (fun j hj => hn j (by omega)))) hp
    · exact add_pos_of_pos_of_nonneg (ih (fun j hj => hn j (by omega)) ⟨i, by omega, hp⟩)
        (hn k (by omega))

private theorem strict_head {m : ℕ} {t s : ℝ} (hs : s ≠ 0)
    (h : ∀ k ≤ m+1, 0 ≤ s*(A m k - t*B m k)) :
    0 < s*(A (m+1) (m+2) - t*B (m+1) (m+2)) := by
  let f := fun j => s*(A m j - t*B m j)
  have id (k : ℕ) : s*(A (m+1) k - t*B (m+1) k) = scan f (f (m+1)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change s*((A (m+1) k + A m k) - t*(B (m+1) k + B m k)) = _ + f k
      rw [← ih]; dsimp [f]; ring
  rw [id]
  obtain ⟨i,hi,hp⟩ := nonflat m t
  rw [residual_eq] at hp
  exact scan_pos (h _ le_rfl) (fun j hj => h j (by omega))
    ⟨i, by omega, lt_of_le_of_ne (h i hi) (Ne.symm (mul_ne_zero hs hp))⟩

private theorem head_strict {m : ℕ} {l u : ℝ}
    (h : ∀ k ≤ m+1, l ≤ ratio m k ∧ ratio m k ≤ u) : l < headRatio (m+1) ∧ headRatio (m+1) < u := by
  have gl := strict_head (m := m) (t := l) (s := 1) (by norm_num) (by
    intro i hi
    have v := (le_div_iff₀ (denom_pos m i)).mp (h i hi).1
    linarith)
  have gu := strict_head (m := m) (t := u) (s := -1) (by norm_num) (by
    intro i hi
    have v := (div_le_iff₀ (denom_pos m i)).mp (h i hi).2
    linarith)
  exact ⟨(lt_div_iff₀ (denom_pos _ _)).2 (by linarith),
    (div_lt_iff₀ (denom_pos _ _)).2 (by linarith)⟩

/-- Two updates send every ratio strictly inside any closed enclosure of the old row. -/
theorem two_step_strict {m : ℕ} {l u : ℝ}
    (h : ∀ k ≤ m+1, l ≤ ratio m k ∧ ratio m k ≤ u) (k : ℕ) (hk : k ≤ m+3) :
    l < ratio (m+2) k ∧ ratio (m+2) k < u := by
  obtain ⟨hl,hu⟩ := head_strict h
  obtain ⟨bl,bu⟩ := next_bounds (m+1) l u (future_mem h 1) k hk
  constructor
  · apply lt_of_lt_of_le _ bl
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  · apply lt_of_le_of_lt bu
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith

private theorem strict_interior {m : ℕ} {l u : ℝ}
    (h : ∀ k ≤ m+1, l ≤ ratio m k ∧ ratio m k ≤ u) : l < critical ∧ critical < u := by
  obtain ⟨lh,uh⟩ := head_strict h
  obtain ⟨cl,cu⟩ := enclosure (m := m+2) (fun k hk => next_bounds (m+1) _ _ (future_mem h 1) k hk)
  rw [div_le_iff₀ (by positivity)] at cl
  rw [le_div_iff₀ (by positivity)] at cu
  constructor <;> nlinarith

private theorem strict_low (m : ℕ) : ∃ k ≤ m+1, ratio m k < critical := by
  by_contra! hn
  exact (lt_irrefl critical) (strict_interior (m := m) (fun k hk => ⟨hn k hk,(ratio_mem _ _ hk).2⟩)).1

private theorem strict_high (m : ℕ) : ∃ k ≤ m+1, critical < ratio m k := by
  by_contra! hn
  exact (lt_irrefl critical) (strict_interior (m := m) (fun k hk => ⟨(ratio_mem _ _ hk).1,hn k hk⟩)).2

/-- First-column convergence; the error bound above also holds for any moving column. -/
theorem head_tendsto : Filter.Tendsto headRatio Filter.atTop (nhds critical) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨d,hd⟩ := rate_small ε he 0
  simp only [Nat.zero_add] at hd
  refine ⟨d, fun n hn => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (uniform_error n (n+1) le_rfl)
  apply lt_of_le_of_lt _ hd
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)

/-- Exactly the critical threshold leaves strict signs on both sides in every row. -/
theorem persistent_iff (t : ℝ) :
    (∀ m, (∃ k ≤ m+1, ratio m k < t) ∧ (∃ k ≤ m+1, t < ratio m k)) ↔ t = critical := by
  constructor
  · intro h
    rcases lt_trichotomy t critical with hl | he | hu
    · obtain ⟨d,hd⟩ := rate_small (critical-t) (sub_pos.mpr hl) 0
      obtain ⟨k,hk,ht⟩ := (h d).1
      have b := (abs_le.mp (uniform_error d k hk)).1
      simp only [Nat.zero_add] at hd
      linarith
    · exact he
    · obtain ⟨d,hd⟩ := rate_small (t-critical) (sub_pos.mpr hu) 0
      obtain ⟨k,hk,ht⟩ := (h d).2
      have b := (abs_le.mp (uniform_error d k hk)).2
      simp only [Nat.zero_add] at hd
      linarith
  · rintro rfl m; exact ⟨strict_low m, strict_high m⟩

/-- An explicit finite-row test for one-sidedness at any other threshold. -/
theorem separated {t : ℝ} (m : ℕ) (sep : 1/((m:ℝ)+2) < |t-critical|) :
    (∀ k ≤ m+1, t < ratio m k) ∨ (∀ k ≤ m+1, ratio m k < t) := by
  by_cases h : t ≤ critical
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
    left; intro k hk
    linarith [(abs_le.mp (uniform_error m k hk)).1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at sep
    right; intro k hk
    linarith [(abs_le.mp (uniform_error m k hk)).2]

theorem eventually_separated {t : ℝ} (ht : t ≠ critical) :
    ∃ m, ∀ n ≥ m, (∀ k ≤ n+1, t < ratio n k) ∨ (∀ k ≤ n+1, ratio n k < t) := by
  obtain ⟨m,hm⟩ := rate_small |t-critical| (abs_pos.mpr (sub_ne_zero.mpr ht)) 0
  simp only [Nat.zero_add] at hm
  refine ⟨m, fun n hn => separated n (lt_of_le_of_lt ?_ hm)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)

end GouldThreshold
