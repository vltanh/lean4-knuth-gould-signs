import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Circular sign variation in the Gould and Bell triangles

The formal row `n` is Knuth's row `n + 2` and its columns start at zero.
Only columns less than the width have combinatorial meaning. -/

namespace KnuthGould

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The new right endpoint is the previous left endpoint. -/
def RowStep (m : Nat) (x y : Nat → K) : Prop :=
  y m = x 0 ∧ ∀ k < m, y k = y (k + 1) + x k

def Triangle (r : Nat → Nat → K) : Prop :=
  ∀ n, RowStep (n + 2) (r n) (r (n + 1))

private def segmentSum (x : Nat → K) (k : Nat) : Nat → K
  | 0 => 0
  | len + 1 => x k + segmentSum x (k + 1) len

def nextRow (m : Nat) (x : Nat → K) (k : Nat) : K :=
  segmentSum x k (m - k) + x 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem nextRow_step (m : Nat) (x : Nat → K) : RowStep m x (nextRow m x) := by
  constructor
  · simp [nextRow, segmentSum]
  · intro k hk
    unfold nextRow
    rw [show m - k = (m - (k + 1)) + 1 by omega, segmentSum]
    ac_rfl

/-- Iterate the Bell-triangle addition rule, starting with a two-cell seed. -/
def rows (u v : K) : Nat → Nat → K
  | 0 => fun k => if k = 0 then u else v
  | n + 1 => nextRow (n + 2) (rows u v n)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rows_triangle (u v : K) : Triangle (rows u v) :=
  fun n => nextRow_step (n + 2) _

def bell : Nat → Nat → K := rows 2 1
def gould : Nat → Nat → K := rows 1 1
def residual (t : K) (n k : Nat) : K := gould n k - t * bell n k

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem residual_triangle (t : K) : Triangle (residual t) := by
  intro n
  obtain ⟨h₁, h₂⟩ := rows_triangle (1 : K) 1 n
  obtain ⟨h₃, h₄⟩ := rows_triangle (2 : K) 1 n
  constructor
  · simp only [residual, gould, bell, h₁, h₃]
  · intro k hk
    simp only [residual, gould, bell, h₂ k hk, h₄ k hk]
    ring

/-- A drop between two samples forces a positive summand in between. -/
theorem positive_drop {m : Nat} {x y : Nat → K} (s : RowStep m x y)
    {a b : Nat} (hab : a ≤ b) (hbm : b ≤ m) (hd : y b < y a) :
    ∃ i, a ≤ i ∧ i < b ∧ 0 < x i := by
  induction b with
  | zero =>
      have h : a = 0 := by omega
      subst a
      exact (lt_irrefl _ hd).elim
  | succ b ih =>
      by_cases hb : 0 < x b
      · have h : a ≤ b := by
          by_contra! h
          have he : a = b + 1 := by omega
          exact (ne_of_lt hd) (congrArg y he.symm)
        exact ⟨b, h, by omega, hb⟩
      · have hr := s.2 b (by omega)
        have hd' : y b < y a := by linarith [le_of_not_gt hb]
        have h : a ≤ b := by
          by_contra! h
          have he : a = b + 1 := by omega
          exact (ne_of_lt hd) (congrArg y he.symm)
        obtain ⟨i, hi, hj, hs⟩ := ih h (by omega) hd'
        exact ⟨i, hi, by omega, hs⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem RowStep.neg {m : Nat} {x y : Nat → K} (s : RowStep m x y) :
    RowStep m (fun i => -x i) (fun i => -y i) := by
  constructor
  · exact congrArg Neg.neg s.1
  · intro i hi
    simp only [s.2 i hi, neg_add_rev, add_comm]

/-- A rise between two samples forces a negative summand in between. -/
theorem negative_rise {m : Nat} {x y : Nat → K} (s : RowStep m x y)
    {a b : Nat} (hab : a ≤ b) (hbm : b ≤ m) (hd : y a < y b) :
    ∃ i, a ≤ i ∧ i < b ∧ x i < 0 := by
  simpa using positive_drop s.neg hab hbm (neg_lt_neg hd)

/-- Positive at an even index and negative at an odd index. -/
def StrictAt (i : Nat) (v : K) : Prop := if i % 2 = 0 then 0 < v else v < 0

private theorem strictAt_succ_neg (i : Nat) (v : K) :
    StrictAt (i + 1) (-v) ↔ StrictAt i v := by
  by_cases hi : i % 2 = 0
  · simp [StrictAt, hi, show (i + 1) % 2 ≠ 0 by omega]
  · simp [StrictAt, hi, show (i + 1) % 2 = 0 by omega]

/-- An ordered subsequence of `len` strict alternating entries starting positive. -/
def PositiveSamples (m len : Nat) (x : Nat → K) : Prop :=
  ∃ a : Nat → Nat, (∀ i < len, a i < m ∧ StrictAt i (x (a i))) ∧
    ∀ i, i + 1 < len → a i < a (i + 1)

/-- A witness for at least `2*q` changes on a circle, in either orientation. -/
def CyclicSamples (m q : Nat) (x : Nat → K) : Prop :=
  PositiveSamples m (2 * q) x ∨ PositiveSamples m (2 * q) (fun i => -x i)

private theorem step_witness {m : Nat} {x y : Nat → K} (s : RowStep m x y)
    {i a b : Nat} (hab : a < b) (hb : b ≤ m)
    (haS : StrictAt i (y a)) (hbS : StrictAt (i + 1) (y b)) :
    ∃ j, a ≤ j ∧ j < b ∧ StrictAt i (x j) := by
  by_cases hi : i % 2 = 0
  · simp only [StrictAt, hi, ite_true, ite_eq_right (show (i + 1) % 2 ≠ 0 by omega)] at *
    exact positive_drop s hab.le hb (hbS.trans haS)
  · simp only [StrictAt, ite_eq_right hi, ite_eq_left (show (i + 1) % 2 = 0 by omega)] at *
    exact negative_rise s hab.le hb (haS.trans hbS)

private theorem pullPositiveSamples {m q : Nat} {x y : Nat → K} (s : RowStep m x y)
    (h : PositiveSamples (m + 1) (2 * q) y) : CyclicSamples m q x := by
  classical
  obtain ⟨a, hs, ho⟩ := h
  by_cases hq : q = 0
  · subst q
    exact Or.inl ⟨fun i => i, by simp, by simp⟩
  have hwin (i : Nat) (hi : i + 1 < 2 * q) :
      ∃ j, a i ≤ j ∧ j < a (i + 1) ∧ StrictAt i (x j) :=
    step_witness s (ho i hi) (Nat.le_of_lt_succ (hs _ hi).1)
      (hs _ (by omega)).2 (hs _ hi).2
  let w (i : Nat) : Nat := if hi : i + 1 < 2 * q then (hwin i hi).choose else 0
  have hw (i : Nat) (hi : i + 1 < 2 * q) :
      a i ≤ w i ∧ w i < a (i + 1) ∧ StrictAt i (x (w i)) := by
    simpa only [w, dite_eq_left hi] using (hwin i hi).choose_spec
  have hwlt (i : Nat) (hi : i + 2 < 2 * q) : w i < w (i + 1) :=
    (hw i (by omega)).2.1.trans_le (hw (i + 1) hi).1
  have hbound (i : Nat) (hi : i + 1 < 2*q) : w i < m := by
    have := (hw i hi).2.1
    have := (hs (i + 1) hi).1
    omega
  by_cases h0 : x 0 < 0
  · right
    let b : Nat → Nat
      | 0 => 0
      | i + 1 => w i
    have hf := hw 0 (by omega)
    have hfpos : 0 < x (w 0) := by simpa [StrictAt] using hf.2.2
    have hz : 0 < w 0 := by
      by_contra! hh
      have he : w 0 = 0 := by omega
      exact (lt_asymm h0) (he ▸ hfpos)
    refine ⟨b, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
          have hm := hbound 0 (by omega)
          exact ⟨by dsimp [b]; omega, by simpa [b, StrictAt] using h0⟩
      | succ i =>
          exact ⟨hbound i hi, (strictAt_succ_neg i _).2 (hw i hi).2.2⟩
    · intro i hi
      cases i with
      | zero => exact hz
      | succ i => exact hwlt i (by omega)
  · left
    let last := 2 * q - 1
    have hlast : last < 2 * q := by dsimp [last]; omega
    have hod : last % 2 ≠ 0 := by dsimp [last]; omega
    have hneg : y (a last) < 0 := by simpa [StrictAt, hod] using (hs last hlast).2
    have hdm : y (a last) < y m := by
      rw [s.1]
      exact hneg.trans_le (le_of_not_gt h0)
    obtain ⟨z, haz, hzm, hzs⟩ := negative_rise s (Nat.le_of_lt_succ (hs last hlast).1)
      le_rfl hdm
    let b := fun i => if i = last then z else w i
    refine ⟨b, ?_, ?_⟩
    · intro i hi
      by_cases he : i = last
      · subst i
        exact ⟨by simpa [b] using hzm, by simpa [b, StrictAt, hod] using hzs⟩
      · have hii : i + 1 < 2 * q := by dsimp [last] at he; omega
        exact ⟨by simpa [b, he] using hbound i hii, by simpa [b, he] using (hw i hii).2.2⟩
    · intro i hi
      have he : i ≠ last := by dsimp [last]; omega
      by_cases hef : i + 1 = last
      · have h := (hw i hi).2.1
        rw [hef] at h
        simpa [b, he, hef] using h.trans_le haz
      · have hii : i + 2 < 2 * q := by dsimp [last] at hef; omega
        simpa [b, he, hef] using hwlt i hii

/-- A Bell-triangle integration step never increases cyclic sign variation.
The row length, initial values, and desired number of changes are arbitrary. -/
theorem cyclicSamples_predecessor {m q : Nat} {x y : Nat → K} (s : RowStep m x y)
    (h : CyclicSamples (m + 1) q y) : CyclicSamples m q x := by
  rcases h with h | h
  · exact pullPositiveSamples s h
  · rcases pullPositiveSamples s.neg h with h' | h'
    · exact Or.inr h'
    · exact Or.inl (by simpa using h')

def PositiveFour (m : Nat) (x : Nat → K) : Prop :=
  ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < m ∧
    0 < x a ∧ x b < 0 ∧ 0 < x c ∧ x d < 0

/-- Four alternating strict samples, in either orientation. Zeros can be skipped. -/
def AlternatingFour (m : Nat) (x : Nat → K) : Prop :=
  PositiveFour m x ∨ PositiveFour m (fun i => -x i)

private theorem four_samples_iff (m : Nat) (x : Nat → K) :
    PositiveSamples m 4 x ↔ PositiveFour m x := by
  constructor
  · rintro ⟨a, hs, ho⟩
    refine ⟨a 0, a 1, a 2, a 3, ho 0 (by decide), ho 1 (by decide), ho 2 (by decide),
      (hs 3 (by decide)).1, ?_, ?_, ?_, ?_⟩
    · simpa [StrictAt] using (hs 0 (by decide)).2
    · simpa [StrictAt] using (hs 1 (by decide)).2
    · simpa [StrictAt] using (hs 2 (by decide)).2
    · simpa [StrictAt] using (hs 3 (by decide)).2
  · rintro ⟨a,b,c,d,hab,hbc,hcd,hdm,ha,hb,hc,hd⟩
    let f : Nat → Nat
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d
    refine ⟨f, ?_, ?_⟩
    · intro i hi
      have hz : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hz with rfl | rfl | rfl | rfl <;> simp [f, StrictAt, ha, hb, hc, hd] <;> omega
    · intro i hi
      have hz : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hz with rfl | rfl | rfl <;> simp [f, hab, hbc, hcd]

private theorem four_cyclic_iff (m : Nat) (x : Nat → K) :
    CyclicSamples m 2 x ↔ AlternatingFour m x :=
  or_congr (four_samples_iff m x) (four_samples_iff m (fun i => -x i))

/-- Every alternating quadruple lifts across one Bell-triangle step. -/
theorem alternatingFour_predecessor {m : Nat} {x y : Nat → K} (s : RowStep m x y)
    (h : AlternatingFour (m + 1) y) : AlternatingFour m x :=
  (four_cyclic_iff m x).mp (cyclicSamples_predecessor s ((four_cyclic_iff _ _).mpr h))

/-- Every two-cell seed gives at most two strict cyclic sign changes in every row.
Indeed, four alternating samples characterize at least four cyclic changes. -/
theorem triangle_no_alternating_four {r : Nat → Nat → K} (tr : Triangle r) (n : Nat) :
    ¬ AlternatingFour (n + 2) (r n) := by
  induction n with
  | zero =>
      intro h
      rcases h with h | h <;> obtain ⟨a,b,c,d,hab,hbc,hcd,hdm,_⟩ := h <;> omega
  | succ n ih =>
      exact fun h => ih (alternatingFour_predecessor (tr n) h)

/-- Simultaneous level-set theorem for every coefficient `t`, including ties. -/
theorem residual_no_alternating_four (t : K) (n : Nat) :
    ¬ AlternatingFour (n + 2) (residual t n) :=
  triangle_no_alternating_four (residual_triangle t) n

end KnuthGould
