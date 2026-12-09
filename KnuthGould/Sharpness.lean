module

public import KnuthGould.Interlace
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # A sharp polynomial crossing example in every degree

One fixed rational slope works in the shortest row that can exhibit `d+3`
crossings. A binomial-basis polynomial is built by discrete antidifferentiation.
-/

@[expose] public section

namespace KnuthGould.Sharpness

open Finset Polynomial

private def phase (k : ℕ) : ℚ := if k % 2 = 0 then -1 else 1

private theorem phase_next (k : ℕ) : phase (k+1) = -phase k := by
  unfold phase
  split <;> split <;> norm_num <;> omega

private def amp : ℕ → ℚ
  | 0 => 1/16
  | d+1 => amp d / 2

private theorem amp_pos (d : ℕ) : 0 < amp d := by
  induction d with
  | zero => norm_num [amp]
  | succ d ih => exact div_pos ih (by norm_num)

/-- An alternating signal with an extra magnitude of `1/8` at its last sample. -/
private def signal (d k : ℕ) := phase k * (amp d + if k = d+3 then (1/8:ℚ) else 0)

private theorem signal_step (d k : ℕ) (hk : k ≤ d+3) :
    signal (d+1) k - signal (d+1) (k+1) = signal d k := by
  have h0 : k ≠ d+1+3 := by omega
  have h1 : k+1 = d+1+3 ↔ k = d+3 := by omega
  simp only [signal, amp, phase_next, ite_eq_right h0, h1]
  split <;> ring

private def target (d k : ℕ) : ℚ := residual (5/8) (d+2) k - signal d k

private theorem target_step (d k : ℕ) (hk : k ≤ d+3) :
    target (d+1) (k+1) = target (d+1) k - target d k := by
  have r := (residual_triangle (5/8:ℚ) (d+2)).2 k (by omega)
  have s := signal_step d k hk
  unfold target
  rw [show d+1+2 = d+2+1 by omega]
  linarith

/-- The ordinary discrete Newton basis, evaluated on natural nodes. -/
private def series (d : ℕ) (c : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ range (d+1), c i * (k.choose i : ℚ)

private def liftCoeff (z : ℚ) (c : ℕ → ℚ) : ℕ → ℚ
  | 0 => z
  | j+1 => -c j

private theorem series_zero (d : ℕ) (z : ℚ) (c : ℕ → ℚ) :
    series (d+1) (liftCoeff z c) 0 = z := by
  rw [series, sum_range_succ']; simp [liftCoeff]

private theorem series_step (d : ℕ) (z : ℚ) (c : ℕ → ℚ) (k : ℕ) :
    series (d+1) (liftCoeff z c) (k+1) = series (d+1) (liftCoeff z c) k - series d c k := by
  simp only [series]
  rw [sum_range_succ' (n := d+1), sum_range_succ' (n := d+1)]
  simp only [liftCoeff, Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right,
    Nat.cast_one, mul_one, mul_add, sum_add_distrib, neg_mul, sum_neg_distrib]
  ring

private theorem newton_rep (d : ℕ) :
    ∃ c : ℕ → ℚ, ∀ k ≤ d+3, target d k = series d c k := by
  induction d with
  | zero =>
    refine ⟨fun _ => -5/16, ?_⟩
    intro k hk
    have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨liftCoeff (target (d+1) 0) c, ?_⟩
    intro k hk
    induction k with
    | zero => exact (series_zero ..).symm
    | succ k ih =>
      rw [target_step d k (by omega), series_step, ih (by omega), hc k (by omega)]

private noncomputable def interpolant (d : ℕ) (c : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ range (d+1), C (c i / (i.factorial:ℚ)) * descPochhammer ℚ i

private theorem eval_interpolant (d : ℕ) (c : ℕ → ℚ) (k : ℕ) :
    (interpolant d c).eval (k:ℚ) = series d c k := by
  simp only [interpolant, series, eval_finsetSum, eval_mul, eval_C]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_choose_eq_descPochhammer_div ℚ k i]
  ring

private theorem degree_interpolant (d : ℕ) (c : ℕ → ℚ) : (interpolant d c).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le _ _
  intro i hi
  apply (natDegree_C_mul_le ..).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

private theorem signal_crosses (d : ℕ) : Crosses (d+4) (d+3) (signal d) := by
  refine ⟨id, fun k => k % 2 == 1, ?_, ?_⟩
  · intro k hk
    refine ⟨by simp; omega, ?_⟩
    have a : 0 < amp d + (if k = d+3 then (1/8:ℚ) else 0) := by
      split <;> linarith [amp_pos d]
    by_cases hp : k % 2 = 0
    · have hsign : (k % 2 == 1) = false := by simp [hp]
      change StrictSide (k % 2 == 1) (signal d k)
      rw [hsign]
      change phase k * _ < 0
      rw [show phase k = -1 by simp [phase, hp]]
      exact mul_neg_of_neg_of_pos (by norm_num) a
    · have hp' : k % 2 = 1 := by omega
      have hsign : (k % 2 == 1) = true := by simp [hp']
      change StrictSide (k % 2 == 1) (signal d k)
      rw [hsign]
      change 0 < phase k * _
      rw [show phase k = 1 by simp [phase, hp]]
      exact mul_pos (by norm_num) a
  · intro i _
    refine ⟨Nat.lt_succ_self _, ?_⟩
    by_cases h : i%2=0
    · have h' : (i+1)%2=1 := by omega
      simp [h,h']
    · have h' : (i+1)%2=0 := by omega
      have hi : i%2=1 := by omega
      simp [hi,h']

/-- Every degree realizes the full `d+3` bound at the same rational slope, on
printed row `d+4`, using a polynomial with rational coefficients. -/
theorem all_degrees (d : ℕ) : ∃ P : Polynomial ℚ, P.natDegree = d ∧
    Crosses (d+4) (d+3) (fun k => residual (5/8 : ℚ) (d+2) k - P.eval (k:ℚ)) := by
  obtain ⟨c,hc⟩ := newton_rep d
  let P := interpolant d c
  have cross : Crosses (d+4) (d+3) (fun k => residual (5/8 : ℚ) (d+2) k - P.eval (k:ℚ)) := by
    apply (signal_crosses d).congrOn
    intro k hk
    have h := hc k (by omega)
    change residual (5/8 : ℚ) (d+2) k - signal d k = _ at h
    dsimp [P]; rw [eval_interpolant]; linarith
  refine ⟨P,le_antisymm (degree_interpolant d c) ?_,cross⟩
  by_contra! h
  let n := d+2-(P.natDegree+1)
  have hn : n+(P.natDegree+1) = d+2 := by dsimp [n]; omega
  have bound := polynomial_crossing_bound (5/8 : ℚ) P n
  rw [hn] at bound
  apply bound
  obtain ⟨p,s,hp,hs⟩ := cross
  exact ⟨p,s,fun i hi => hp i (by omega),fun i hi => hs i (by omega)⟩

end KnuthGould.Sharpness
