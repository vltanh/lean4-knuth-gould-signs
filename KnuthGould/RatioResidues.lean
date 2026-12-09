module

public import KnuthGould.Certificate

/-! Determinants modulo 64 for the first columns at scalar orders
`12+ℓ` and `24+ℓ`. The underlying triangle numbers its rows from order 2. -/

@[expose] public section

namespace KnuthGould.RatioResidues

/-- The actual first-column Gould number of printed row `i+2`. -/
def gouldInt (i : Nat) : Int := (numerators 0 1 i)[0]?.getD 0

/-- At slope -1 the numerator is Gould plus Bell. -/
def bellInt (i : Nat) : Int := (numerators (-1) 1 i)[0]?.getD 0 - gouldInt i

theorem gouldInt_correct (i : Nat) : (gouldInt i : ℝ) = gould i 0 := by
  simpa [gouldInt, residual] using numerators_correct 0 1 (by decide) i 0 (by omega)

theorem bellInt_correct (i : Nat) : (bellInt i : ℝ) = bell i 0 := by
  have h := numerators_correct (-1) 1 (by decide) i 0 (by omega)
  simp [residual] at h
  simp [bellInt, gouldInt_correct, h]

/-- The displayed determinant uses formal row indices 10+ℓ and 22+ℓ. -/
def determinant (ℓ : Nat) : Int :=
  gouldInt (10+ℓ) * bellInt (22+ℓ) - gouldInt (22+ℓ) * bellInt (10+ℓ)

theorem determinant_correct (ℓ : Nat) :
    (determinant ℓ : ℝ) = gould (10+ℓ) 0 * bell (22+ℓ) 0 -
      gould (22+ℓ) 0 * bell (10+ℓ) 0 := by
  simp [determinant, gouldInt_correct, bellInt_correct]

def residues : List Int := [28,60,24,36,20,40,4,60,32,28,52,48]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel computation in the integer triangle, using Euclidean remainders. -/
theorem determinant_residue : ∀ ℓ : Fin 12,
    determinant ℓ % 64 = residues[ℓ.val]?.getD 0 := by decide +kernel

theorem determinant_residue_ne_zero (ℓ : Fin 12) : determinant ℓ % 64 ≠ 0 := by
  rw [determinant_residue]
  exact (by decide : ∀ i : Fin 12, residues[i.val]?.getD 0 ≠ 0) ℓ

theorem determinant_ne_zero (ℓ : Fin 12) : determinant ℓ ≠ 0 := by
  intro h
  simpa [h] using determinant_residue_ne_zero ℓ

theorem first_columns_independent (ℓ : Fin 12) :
    gould (10+ℓ.val) 0 * bell (22+ℓ.val) 0 -
    gould (22+ℓ.val) 0 * bell (10+ℓ.val) 0 ≠ (0 : ℝ) := by
  rw [← determinant_correct ℓ.val]
  exact_mod_cast determinant_ne_zero ℓ

end KnuthGould.RatioResidues
