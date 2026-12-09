module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

/-! Definitions for the Gould and Bell triangles and their first-column signs. -/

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
