module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Sign patterns in Knuth's Gould triangle

The Gould and Bell triangles start at printed row 2 with `(1, 1)` and `(2, 1)`.
Each successor starts on the right with the preceding left endpoint and adds the preceding
entries from right to left. Lean row `n` has width `n + 2`, with column zero on the left.

At any slope `t`, the positive and negative entries of the Gould row minus `t` times the
Bell row each form at most one block in cyclic order after zeros are deleted. The
Euler–Gompertz integral uniquely gives both signs in every row, and every ratio is within
the reciprocal row width of the integral. A polynomial barrier of degree `d` allows at most
`d + 3` strict linear crossings, and rational barriers attain this bound in every degree.

In the first column, the scalar convention uses `ρ 0 = -δ` and `ρ 1 = 1 - δ`; from printed
row 2 on, `ρ n` is the left residual at slope `δ`. Changes are marked by the first term of
the new sign after zeros are removed. Their gaps are asymptotic to half the logarithm of
the index, and their count strictly below `N` is asymptotic to `2 * N / log N`. The
comparison phase uses the upper saddle with `s + log s = log x + 2πi`, with principal
complex logarithm. Each sign separately has sharp normalized logarithmic peak rate
`-2 * π ^ 2` relative to the Bell numbers.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

open Filter Real Set
open scoped Topology

noncomputable section

namespace KnuthGould

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Sum a consecutive segment beginning at column `k`. -/
def segmentSum (x : Nat → K) (k : Nat) : Nat → K
  | 0 => 0
  | len + 1 => x k + segmentSum x (k + 1) len

/-- The old left endpoint plus the suffix beginning at column `k`. -/
def nextRow (m : Nat) (x : Nat → K) (k : Nat) : K :=
  segmentSum x k (m - k) + x 0

/-- Iterate the Bell-triangle addition rule, starting with a two-cell seed. -/
def rows (u v : K) : Nat → Nat → K
  | 0 => fun k => if k = 0 then u else v
  | n + 1 => nextRow (n + 2) (rows u v n)

/-- Bell row of width `n + 2`, with columns starting at zero. -/
def bell : Nat → Nat → K := rows 2 1

/-- Gould row with the same indexing as `bell`. -/
def gould : Nat → Nat → K := rows 1 1

/-- Residual at slope `t`. -/
def residual (t : K) (n k : Nat) : K := gould n k - t * bell n k

/-- Positive at an even index and negative at an odd index. -/
def StrictAt (i : Nat) (v : K) : Prop := if i % 2 = 0 then 0 < v else v < 0

/-- An ordered subsequence of `len` strict alternating entries starting positive. -/
def PositiveSamples (m len : Nat) (x : Nat → K) : Prop :=
  ∃ a : Nat → Nat, (∀ i < len, a i < m ∧ StrictAt i (x (a i))) ∧
    ∀ i, i + 1 < len → a i < a (i + 1)

/-- A witness for at least `2*q` changes on a circle, in either orientation. -/
def CyclicSamples (m q : Nat) (x : Nat → K) : Prop :=
  PositiveSamples m (2 * q) x ∨ PositiveSamples m (2 * q) (fun i => -x i)

def PositiveFour (m : Nat) (x : Nat → K) : Prop :=
  ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < m ∧
    0 < x a ∧ x b < 0 ∧ 0 < x c ∧ x d < 0

/-- Four alternating strict samples, in either orientation. Zeros can be skipped. -/
def AlternatingFour (m : Nat) (x : Nat → K) : Prop :=
  PositiveFour m x ∨ PositiveFour m (fun i => -x i)

/-- The chosen side of zero. -/
def StrictSide (positive : Bool) (x : K) : Prop := if positive then 0 < x else x < 0

/-- Strict alternating samples in the first `w` columns, witnessed in increasing order. -/
def Crosses (w s : Nat) (f : Nat → K) : Prop :=
  ∃ (p : Nat → Nat) (sign : Nat → Bool),
    (∀ i ≤ s, p i < w ∧ StrictSide (sign i) (f (p i))) ∧
    (∀ i < s, p i < p (i + 1) ∧ sign (i + 1) = !(sign i))

namespace Integral

def kernel (x : ℝ) := exp (1 - exp x)
def primitive (x : ℝ) := ∫ t in (0 : ℝ)..x, kernel t

/-- Euler–Gompertz constant as the limit of truncated integrals. -/
def delta : ℝ := sSup (range primitive)

end Integral

namespace Contour

/-- Scalar Gould residual with the sequence convention at indices zero and one. -/
def rho : ℕ → ℝ
  | 0 => -Integral.delta
  | 1 => 1 - Integral.delta
  | n + 2 => residual Integral.delta n 0

end Contour

namespace BellReference

def scalar : ℕ → ℝ
  | 0 | 1 => 1
  | n + 2 => bell n 0

end BellReference

/-- Log of the first-column residual relative to its Bell number, on the
natural scaling for the peaks. Used on indices satisfying s * Contour.rho n > 0. -/
def scalarPeakValue (s : ℝ) (n : ℕ) : ℝ :=
  (log (n : ℝ)) ^ 2 / n * log (s * Contour.rho n / BellReference.scalar n)

namespace Saddle

def angle (u : ℝ) := arctan u⁻¹
def height (u : ℝ) := 2 * π - angle u
def abscissa (u : ℝ) := u * height u
def radialExcess (u : ℝ) := log (1 + (u⁻¹) ^ 2) / 2
def logIndex (u : ℝ) := abscissa u + log (abscissa u) + radialExcess u
def saddle (u : ℝ) : ℂ := ⟨abscissa u, height u⟩

/-- The saddle action divided by x. Multiplication by x recovers x/s − x log s. -/
def action (s : ℂ) : ℂ := s⁻¹ - Complex.log s

/-- Invert the log-index on the branch with parameter at least one. -/
def parameter (ell : ℝ) : ℝ := by
  classical
  exact if logIndex 1 ≤ ell then
    if h : ∃ u, 1 ≤ u ∧ logIndex u = ell then h.choose else 1
  else 1

def upperAt (x : ℝ) := saddle (parameter (log x))

/-- Unwrapped phase of the leading upper-saddle term, including the Gaussian factor. -/
def gaussianPhase (x : ℝ) := x * -(action (upperAt x)).im + (1 + upperAt x).arg / 2

/-- The first nonzero sample of the new sign between the natural floor-based
bracketing endpoints. Interior zero samples are allowed. -/
def CrossingMark (f : ℕ → ℝ) (j : ℤ) (t : ℝ) (m : ℕ) : Prop :=
  m ∈ Ioc (⌊t⌋₊ - 1) (⌊t⌋₊ + 2) ∧ 0 < (-1 : ℝ) ^ j * f m ∧
    (∀ i ∈ Ico (⌊t⌋₊ - 1) m, (-1 : ℝ) ^ j * f i ≤ 0) ∧
    (∀ i ∈ Icc m (⌊t⌋₊ + 2), 0 ≤ (-1 : ℝ) ^ j * f i) ∧ (-1 : ℝ) ^ j * f (⌊t⌋₊ - 1) < 0

/-- First index of the new strict sign, disregarding intervening zeros. -/
def ChangeAt (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ p < n, f p * f n < 0 ∧ ∀ q ∈ Ioo p n, f q = 0

/-- Number of changes at indices strictly below N, after deleting zeros. -/
def changeCount (f : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical exact Nat.count (ChangeAt f) N

end Saddle

end KnuthGould

end

-- END SHARED DEFINITIONS

namespace KnuthGouldChallenge

open KnuthGould KnuthGould.Contour KnuthGould.Saddle Filter Real Set
open scoped Topology

noncomputable section

/-- Printed row four in left-to-right order. -/
theorem printed_row_four :
    List.ofFn (fun k : Fin 4 => (gould 2 k : ℚ)) = [9, 6, 4, 3] ∧
    List.ofFn (fun k : Fin 4 => (bell 2 k : ℚ)) = [15, 10, 7, 5] := by sorry

/-- The usual improper integral for the Euler–Gompertz constant. -/
theorem euler_gompertz_integral :
    Tendsto (fun y : ℝ => ∫ v in (0 : ℝ)..y, exp (-v) / (1 + v)) atTop (𝓝 Integral.delta) := by sorry

/-- At every real slope, the strict signs form at most one block of each sign on a circle. -/
theorem cyclic_variation (t : ℝ) (n : ℕ) :
    ¬ AlternatingFour (n + 2) (residual t n) := by sorry

/-- At the integral slope, the maximal even alternating subsequence has length two. -/
theorem critical_cyclic_variation (n : ℕ) :
    CyclicSamples (n + 2) 1 (residual Integral.delta n) ∧
    ∀ q : ℕ, 2 ≤ q → ¬ CyclicSamples (n + 2) q (residual Integral.delta n) := by sorry

/-- The integral is the unique slope with both strict signs in every printed row from row two. -/
theorem unique_mixed_slope (t : ℝ) :
    (∀ n, (∃ k < n + 2, residual t n k < 0) ∧
      (∃ k < n + 2, 0 < residual t n k)) ↔ t = Integral.delta := by sorry

/-- All ratios in a row of width `n + 2` are within its reciprocal width of the integral. -/
theorem uniform_ratio_error (n k : ℕ) (hk : k < n + 2) :
    |(gould n k : ℝ) / bell n k - Integral.delta| ≤ 1 / ((n : ℝ) + 2) := by sorry

/-- Subtracting a degree-`d` polynomial allows at most `d + 3` strict linear crossings. -/
theorem polynomial_crossing_bound (t : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    ¬ Crosses (n + 2) (P.natDegree + 4) (fun k => residual t n k - P.eval (k : ℝ)) := by sorry

/-- A rational barrier attains the degree bound at slope `5 / 8` on the shortest possible row. -/
theorem polynomial_crossing_sharp (d : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree = d ∧
      Crosses (d + 4) (d + 3) (fun k => residual (5 / 8 : ℚ) (d + 2) k - P.eval (k : ℚ)) := by sorry

/-- Printed row eighteen crosses height 375 three times at the Euler–Gompertz slope. -/
theorem critical_horizontal_crossings :
    Crosses 18 3 (fun k => residual Integral.delta 16 k - 375) := by sorry

/-- At the integral slope, row `d + 4` cannot attain the polynomial crossing bound. -/
theorem critical_minimum_row (P : Polynomial ℝ) :
    ¬ Crosses (P.natDegree + 4) (P.natDegree + 3)
      (fun k => residual Integral.delta (P.natDegree + 2) k - P.eval (k : ℝ)) := by sorry

/-- The first saddle has positive real part eventually and satisfies the first upper branch equation. -/
theorem first_upper_saddle :
    ∀ᶠ x : ℝ in atTop, 0 < (upperAt x).re ∧
      upperAt x + Complex.log (upperAt x) = (log x : ℂ) + (2 * π : ℝ) * Complex.I := by sorry

/-- Late first-column changes are exactly the marks in the phase crossing brackets. -/
theorem scalar_change_brackets :
    ∀ᶠ n : ℕ in atTop, ChangeAt rho n ↔
      ∃ (t : ℝ) (j : ℤ), gaussianPhase t = j * π ∧ CrossingMark rho j t n := by sorry

/-- Successive first-column change marks have asymptotically half-logarithmic gaps. -/
theorem scalar_run_spacing :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ᶠ j : ℕ in atTop, m j < m (j + 1) ∧ ChangeAt rho (m j) ∧ ChangeAt rho (m (j + 1)) ∧
        ∀ k ∈ Ioo (m j) (m (j + 1)), ¬ ChangeAt rho k) ∧
      Tendsto (fun j => ((m (j + 1) : ℝ) - (m j : ℝ)) / log (m j)) atTop (𝓝 (1 / 2 : ℝ)) := by sorry

/-- Counting changes strictly before the index agrees with the comparison phase up to bounded error. -/
theorem scalar_phase_count_bounded :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(changeCount rho n : ℝ) - gaussianPhase n / π| ≤ C := by sorry

/-- The number of changes strictly before `n` is asymptotic to `2 * n / log n`. -/
theorem scalar_count_asymptotic :
    Tendsto (fun n : ℕ => log (n : ℝ) / n * (changeCount rho n : ℝ)) atTop (𝓝 2) := by sorry

/-- The sharp logarithmic peak rate is the same on each strict-sign subsequence. -/
theorem scalar_signed_peak_rate (s : ℝ) (hs : |s| = 1) :
    Filter.limsup (scalarPeakValue s)
      (atTop ⊓ Filter.principal {n : ℕ | 0 < s * rho n}) = -(2 * π ^ 2) := by sorry

/-- Any fixed multiplicative window eventually contains peaks of each specified sign. -/
theorem scalar_signed_peak_window (s ε b : ℝ) (hs : |s| = 1) (hε : 0 < ε)
    (hb : b < -(2 * π ^ 2)) :
    ∀ᶠ N : ℕ in atTop, ∃ n ≥ N, (n : ℝ) ≤ (1 + ε) * N ∧
      0 < s * rho n ∧ b < (log (n : ℝ)) ^ 2 / n * log (s * rho n / BellReference.scalar n) := by sorry

end

end KnuthGouldChallenge
