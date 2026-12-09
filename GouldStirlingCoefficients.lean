import Mathlib.Data.Nat.Factorial.Basic

/-!
Exact integer-polynomial arithmetic for the orders 3 and 4 of the Gould
saddle. A list holds the coefficients of a polynomial in ascending powers
of `w = 1 + s`. The Gaussian contractions are enumerated by partitions of
angular weight `2*k`; the expansion and its denominators are described in
`research/phase-brackets.md`.
-/

namespace KnuthGould.StirlingCoefficients

private def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: add xs ys

private def scale (a : ℤ) (p : List ℤ) := p.map (a * ·)

private def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, p => add (scale x p) (0 :: mul xs p)

private def trim (p : List ℤ) := (p.reverse.dropWhile (· == 0)).reverse

private def derivative (p : List ℤ) :=
  ((p.drop 1).zipIdx 1).map fun (c, i) => c * (i : ℤ)

/-- `touchard i` represents P_(i+1), where P_1 = 1 and
P_(m+1) = w P_m + (w-1) P'_m. -/
def touchard : ℕ → List ℤ
  | 0 => [1]
  | i+1 =>
    let p := touchard i
    let d := derivative p
    trim (add (0 :: p) (add (0 :: d) (scale (-1) d)))

/-- Integer partitions of the given weight, with parts in decreasing order. -/
def partitions : (n : ℕ) → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range (n+1)).flatMap fun i =>
    (((partitions (n-i)).filter fun qs => qs.headD 0 ≤ i+1).map ((i+1) :: ·))
termination_by n => n
decreasing_by omega

/-- The denominator of the multinomial multiplicity. Part j denotes
a block of j+2 angular derivatives. We divide by the permutations of
equal blocks and by permutations within each block. -/
private def multiplicityDenom (k : ℕ) (parts : List ℕ) :=
  (parts.map fun j => (j+2).factorial).prod *
  ((List.range (2*k+1)).map fun j => (parts.count j).factorial).prod

/-- Common scalar denominator of the order-k Gaussian contractions. -/
def commonDenom (k : ℕ) := 2^(3*k) * (3*k).factorial

private def momentDenom (q : ℕ) := 2^q * q.factorial

/-- Sum of Gaussian contractions multiplied by w^(3k) and commonDenom k.
For l factors the total angular degree is 2q with q=k+l. The moment
(2q-1)!!/(2q)! gives 1/(2^q q!) and i^(2q) gives the sign. -/
def numerator (k : ℕ) : List ℤ :=
  trim <| (partitions (2*k)).foldl (fun acc parts =>
    let q := k + parts.length
    let mult := (2*q).factorial / multiplicityDenom k parts
    let factor := (commonDenom k / momentDenom q * mult : ℕ)
    let signed : ℤ := if q % 2 = 0 then (factor : ℤ) else -(factor : ℤ)
    let prod := parts.foldl (fun p j => mul p (touchard (j+1))) [1]
    add acc (List.replicate (3*k-q) 0 ++ scale signed prod)) []

/-- Exactness of the two natural-number divisions in each contraction. -/
def divisionsExact (k : ℕ) : Bool :=
  (partitions (2*k)).all fun parts =>
    let q := k + parts.length
    (2*q).factorial % multiplicityDenom k parts == 0 &&
      commonDenom k % momentDenom q == 0

/-- Coefficients of 414720 w^9 C_3(w-1), highest degree first. -/
def thirdTable : List ℤ :=
  [1112, -636, -10314, 12163, 6339, 3882, -53120, -94512, 347178,
    319550, -1531530, 1426425, -425425]

/-- Coefficients of 39813120 w^12 C_4(w-1), highest degree first. -/
def fourthTable : List ℤ :=
  [-9136, 503584, -1364840, 780504, 50341, 201428, 1070522, 3016788,
    -5383597, -39300456, 9988748, 236798848, -140591165, -707566860,
    1264192930, -808307500, 185910725]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem divisions_exact : (divisionsExact 3 && divisionsExact 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_coefficients :
    (numerator 3).reverse.map (414720 * ·) =
      thirdTable.map ((commonDenom 3 : ℤ) * ·) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourth_coefficients :
    (numerator 4).reverse.map (39813120 * ·) =
      fourthTable.map ((commonDenom 4 : ℤ) * ·) := by decide +kernel

/-- Largest absolute numerator among the negative powers of w. The
positive scalar denominators are the ones in the definitions above. -/
def properMax (k : ℕ) (table : List ℤ) : ℕ :=
  ((table.drop (k+1)).map Int.natAbs).foldl max 0

theorem proper_maxima :
    properMax 3 thirdTable = 1531530 ∧ properMax 4 fourthTable = 1264192930 ∧
    1531530 * 4608 = 17017 * 414720 ∧
    1264192930 * 3981312 = 126419293 * 39813120 := by decide +kernel

end KnuthGould.StirlingCoefficients
