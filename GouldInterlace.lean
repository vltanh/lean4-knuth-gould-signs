import GouldShape
import Mathlib.Algebra.Group.ForwardDiff

/-! # Discrete Rolle interlacing and polynomial crossing bounds

Indices are zero based. In `Crosses w s f`, the number `s` counts strict
changes, so there are `s+1` samples. Arbitrary ties may lie between them. -/

namespace KnuthGould

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Left value minus right value, so the difference of a triangle row is its parent. -/
def rowDiff (f : Nat → K) (i : Nat) : K := f i - f (i+1)

/-- The chosen side of zero. -/
def StrictSide (positive : Bool) (x : K) : Prop := if positive then 0 < x else x < 0

/-- Strict alternating samples in the first `w` columns, witnessed in increasing order. -/
def Crosses (w s : Nat) (f : Nat → K) : Prop :=
  ∃ (p : Nat → Nat) (sign : Nat → Bool),
    (∀ i ≤ s, p i < w ∧ StrictSide (sign i) (f (p i))) ∧
    (∀ i < s, p i < p (i+1) ∧ sign (i+1) = !(sign i))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem adjusted_step (w : Nat) (f : Nat → K) :
    RowStep w (rowDiff f) (fun k => f k - f w + rowDiff f 0) := by
  constructor
  · simp
  · intro k hk
    dsimp [rowDiff]
    ring

/-- An arbitrary family of directed excursions has a signed difference inside
each of its individual gaps. Choosing one witness per gap gives an interlacing
subsequence, with strict ordering even when other entries tie. -/
theorem interlacing_gaps (f : Nat → K) (p : Nat → Nat) (direction : Nat → Bool)
    {w s : Nat} (hp : ∀ i < s, p i < p (i+1) ∧ p (i+1) ≤ w)
    (hd : ∀ i < s, StrictSide (direction i) (f (p i) - f (p (i+1)))) :
    ∃ q : Nat → Nat, (∀ i < s, p i ≤ q i ∧ q i < p (i+1) ∧
      StrictSide (direction i) (rowDiff f (q i))) ∧
      (∀ i, i+1 < s → q i < q (i+1)) := by
  classical
  have ex (i : Nat) : ∃ j : Nat, i < s → p i ≤ j ∧ j < p (i+1) ∧
      StrictSide (direction i) (rowDiff f j) := by
    by_cases hi : i < s
    · obtain ⟨hab, hbm⟩ := hp i hi
      have H := hd i hi
      have step := adjusted_step w f
      cases he : direction i with
      | false =>
        simp only [StrictSide, he, Bool.false_eq_true, ite_false] at H ⊢
        obtain ⟨j, ha, hb, hj⟩ := negative_rise step hab.le hbm (by linarith)
        exact ⟨j, fun _ => ⟨ha, hb, hj⟩⟩
      | true =>
        simp only [StrictSide, he, ite_true] at H ⊢
        obtain ⟨j, ha, hb, hj⟩ := positive_drop step hab.le hbm (by linarith)
        exact ⟨j, fun _ => ⟨ha, hb, hj⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose q hq using ex
  exact ⟨q, hq, fun i hi => lt_of_lt_of_le (hq i (by omega)).2.1 (hq (i+1) hi).1⟩

/-- One difference loses at most one strict crossing. -/
theorem Crosses.rowDiff {w s : Nat} {f : Nat → K} (h : Crosses (w+1) (s+1) f) :
    Crosses w s (KnuthGould.rowDiff f) := by
  obtain ⟨p, sign, points, chain⟩ := h
  have bounds (i : Nat) (hi : i < s+1) := (points (i+1) (by omega)).1
  obtain ⟨q, gaps, increasing⟩ := interlacing_gaps f p sign
    (w := w) (s := s+1) (fun i hi => ⟨(chain i hi).1, by have := bounds i hi; omega⟩) (by
      intro i hi
      have a := (points i (by omega)).2
      have b := (points (i+1) (by omega)).2
      rw [(chain i hi).2] at b
      cases he : sign i <;> simp [he, StrictSide] at a b ⊢ <;> linarith)
  refine ⟨q, sign, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, hj, hs⟩ := gaps i (by omega)
    exact ⟨by have := bounds i (by omega); omega, hs⟩
  · intro i hi
    exact ⟨increasing i (by omega), (chain i (by omega)).2⟩

omit [IsStrictOrderedRing K] in
theorem Crosses.congrOn {w s : Nat} {f g : Nat → K} (h : Crosses w s f)
    (he : ∀ i < w, f i = g i) : Crosses w s g := by
  obtain ⟨p, signs, hp, hs⟩ := h
  exact ⟨p, signs, fun i hi => ⟨(hp i hi).1, he _ (hp i hi).1 ▸ (hp i hi).2⟩, hs⟩

private theorem Crosses.four {w : Nat} {f : Nat → K} (h : Crosses w 3 f) :
    AlternatingFour w f := by
  obtain ⟨p, signs, hp, hs⟩ := h
  obtain ⟨_, a⟩ := hp 0 (by decide)
  obtain ⟨_, b⟩ := hp 1 (by decide)
  obtain ⟨_, c⟩ := hp 2 (by decide)
  obtain ⟨last, d⟩ := hp 3 (by decide)
  obtain ⟨hab, e₁⟩ := hs 0 (by decide)
  obtain ⟨hbc, e₂⟩ := hs 1 (by decide)
  obtain ⟨hcd, e₃⟩ := hs 2 (by decide)
  change signs 1 = !(signs 0) at e₁
  change signs 2 = !(signs 1) at e₂
  change signs 3 = !(signs 2) at e₃
  cases he : signs 0
  · right
    simp [StrictSide, e₃, e₂, e₁, he] at a b c d
    exact ⟨p 0,p 1,p 2,p 3,hab,hbc,hcd,last,neg_pos.mpr a,neg_lt_zero.mpr b,
      neg_pos.mpr c,neg_lt_zero.mpr d⟩
  · left
    simp [StrictSide, e₃, e₂, e₁, he] at a b c d
    exact ⟨p 0,p 1,p 2,p 3,hab,hbc,hcd,last,a,b,c,d⟩

/-- Pull an arbitrary number of strict crossings back through `h` differences.
The starting columns in the resulting crossing certificate lie in their
respective intervening gaps at each step. -/
theorem pull_crossings {r : Nat → Nat → K} (tr : Triangle r)
    (n h s : Nat) (p : Nat → K)
    (H : Crosses (n+h+2) (h+s) (fun k => r (n+h) k - p k)) :
    Crosses (n+2) s (fun k => r n k - ((rowDiff^[h] p) k)) := by
  induction h generalizing p with
  | zero => simpa using H
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    apply ih (rowDiff p)
    have H' : Crosses (n+h+2+1) (h+s+1) (fun k => r (n+(h+1)) k - p k) := by
      rw [show n+h+2+1 = n+(h+1)+2 by omega, show h+s+1 = (h+1)+s by omega]
      exact H
    apply H'.rowDiff.congrOn
    intro i hi
    have e := (tr (n+h)).2 i (by omega)
    dsimp [rowDiff]
    rw [show n+(h+1) = n+h+1 by omega, e]
    ring

/-- All sequences killed by `h` negative forward differences give a bound
of `h + 2` crossings. Only differences on the relevant finite interval matter. -/
theorem difference_crossing_bound {r : Nat → Nat → K} (tr : Triangle r)
    (n h : Nat) (p : Nat → K)
    (vanishes : ∀ k < n+2, (rowDiff^[h] p) k = 0) :
    ¬ Crosses (n+h+2) (h+3) (fun k => r (n+h) k - p k) := by
  intro H
  apply triangle_no_alternating_four tr n
  apply Crosses.four
  exact (pull_crossings tr n h 3 p H).congrOn (fun i hi => by rw [vanishes i hi, sub_zero])

/-- Every horizontal level cuts a residual row at most three times. -/
theorem horizontal_crossing_bound (t H : K) (n : Nat) :
    ¬ Crosses (n+3) 4 (fun k => residual t (n+1) k - H) :=
  difference_crossing_bound (residual_triangle t) n 1 (fun _ => H)
    (fun _ _ => sub_self H)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rowDiff_cast_iter (h : Nat) (f : K → K) (i : Nat) :
    (rowDiff^[h] (fun k : Nat => f k)) i =
      (-1 : K)^h * ((fwdDiff (1:K))^[h] f) i := by
  induction h generalizing i with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (rowDiff^[h] (fun k : Nat => f k)) i -
      (rowDiff^[h] (fun k : Nat => f k)) (i+1) = (-1 : K)^(h+1) *
      (((fwdDiff (1:K))^[h] f) ((i : K)+1) - ((fwdDiff (1:K))^[h] f) i)
    rw [ih i, ih (i+1)]
    push_cast
    rw [pow_succ]
    ring

/-- Subtracting a polynomial of degree d allows at most d+3 strict crossings.
The displayed case starts at printed row d+3. In shorter rows the number of
available gaps alone already gives the bound. -/
theorem polynomial_crossing_bound (t : K) (P : Polynomial K) (n : Nat) :
    ¬ Crosses (n+(P.natDegree+1)+2) (P.natDegree+4)
      (fun k => residual t (n+(P.natDegree+1)) k - P.eval (k : K)) := by
  apply difference_crossing_bound (residual_triangle t) n (P.natDegree+1)
  intro k _
  rw [rowDiff_cast_iter _ (fun x : K => P.eval x) k, P.fwdDiff_iter_degree_add_one_eq_zero]
  simp

omit [IsStrictOrderedRing K] in
/-- The number of strict crossings is less than the number of available cells. -/
theorem Crosses.lt_width {w s : Nat} {f : Nat → K} (h : Crosses w s f) : s < w := by
  obtain ⟨p, _, hp, chain⟩ := h
  have bound (i : Nat) (hi : i ≤ s) : i ≤ p i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (chain i (by omega)).1)
  exact lt_of_le_of_lt (bound s le_rfl) (hp s le_rfl).1

/-- The polynomial crossing bound, covering every printed row from row 2 on. -/
theorem all_rows_polynomial_crossing_bound (t : K) (P : Polynomial K) (n : Nat) :
    ¬ Crosses (n+2) (P.natDegree+4) (fun k => residual t n k - P.eval (k : K)) := by
  by_cases h : P.natDegree+1 ≤ n
  · let m := n - (P.natDegree+1)
    have e : m+(P.natDegree+1) = n := by dsimp [m]; omega
    simpa only [e] using polynomial_crossing_bound t P m
  · intro H
    have := H.lt_width
    omega

/-- Three horizontal crossings already occur on printed row 4. -/
theorem horizontal_sharp_rational :
    Crosses 4 3 (fun k => residual (8/13 : ℚ) 2 k - (-5/26)) := by
  let t : ℚ := 8/13
  have s := residual_triangle t 0
  have u := residual_triangle t 1
  have x₀ : residual t 0 0 = -3/13 := by norm_num [t, residual, gould, bell, rows]
  have x₁ : residual t 0 1 = 5/13 := by norm_num [t, residual, gould, bell, rows]
  have y₂ : residual t 1 2 = -3/13 := s.1.trans x₀
  have y₁ : residual t 1 1 = 2/13 := by rw [s.2 1 (by decide), y₂, x₁]; norm_num
  have y₀ : residual t 1 0 = -1/13 := by rw [s.2 0 (by decide), y₁, x₀]; norm_num
  have z₃ : residual t 2 3 = -1/13 := u.1.trans y₀
  have z₂ : residual t 2 2 = -4/13 := by rw [u.2 2 (by decide), z₃, y₂]; norm_num
  have z₁ : residual t 2 1 = -2/13 := by rw [u.2 1 (by decide), z₂, y₁]; norm_num
  have z₀ : residual t 2 0 = -3/13 := by rw [u.2 0 (by decide), z₁, y₀]; norm_num
  change Crosses 4 3 (fun k => residual t 2 k - (-5/26))
  refine ⟨id, fun i => i % 2 == 1, ?_, ?_⟩
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      change residual t 2 0 - (-5/26) < 0
      rw [z₀]; norm_num
    · refine ⟨by decide, ?_⟩
      change 0 < residual t 2 1 - (-5/26)
      rw [z₁]; norm_num
    · refine ⟨by decide, ?_⟩
      change residual t 2 2 - (-5/26) < 0
      rw [z₂]; norm_num
    · refine ⟨by decide, ?_⟩
      change 0 < residual t 2 3 - (-5/26)
      rw [z₃]; norm_num
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide

end KnuthGould
