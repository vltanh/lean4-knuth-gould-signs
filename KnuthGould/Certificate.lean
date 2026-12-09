module

public import KnuthGould.Mixed

/-! # Single-row integer certificates for the critical slope

The executable `numerators p q n` stores the signed integer quantities
`q A - p B` in printed column order for row `n+2`. Each new row takes a single
backward pass over its predecessor. -/

@[expose] public section

namespace KnuthGould

/-- Backward partial sums including their starting value at the right endpoint. -/
def accumulate (s : Int) : List Int → List Int
  | [] => [s]
  | h :: t =>
      let ys := accumulate s t
      (ys.headD 0 + h) :: ys

theorem accumulate_length (s : Int) (xs : List Int) :
    (accumulate s xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [accumulate, ih]

private theorem accumulate_last (s : Int) (xs : List Int) :
    (accumulate s xs)[xs.length]?.getD 0 = s := by
  induction xs with
  | nil => rfl
  | cons h t ih => simpa [accumulate] using ih

private theorem accumulate_step (s : Int) (xs : List Int) (k : Nat) (hk : k < xs.length) :
    (accumulate s xs)[k]?.getD 0 =
      (accumulate s xs)[k+1]?.getD 0 + xs[k]?.getD 0 := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons h t ih =>
      cases k with
      | zero =>
          simp [accumulate, List.headD_eq_head?_getD, List.head?_eq_getElem?]
      | succ k => simpa [accumulate] using ih k (by simpa using hk)

/-- Exact denominator-cleared residual row at slope `p/q`. -/
def numerators (p q : Int) : Nat → List Int
  | 0 => [q - 2*p, q - p]
  | n+1 =>
      let row := numerators p q n
      accumulate (row.headD 0) row

theorem numerators_length (p q : Int) (n : Nat) : (numerators p q n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numerators, accumulate_length, ih]

private theorem numerator_step (p q : Int) (n : Nat) :
    RowStep (K := ℝ) (n + 2) (fun i => ((numerators p q n)[i]?.getD 0 : ℝ))
      (fun i => ((numerators p q (n+1))[i]?.getD 0 : ℝ)) := by
  let xs := numerators p q n
  have hlen : xs.length = n + 2 := numerators_length _ _ _
  constructor
  · change ((accumulate (xs.headD 0) xs)[n+2]?.getD 0 : ℝ) = _
    rw [← hlen, accumulate_last]
    simp [xs, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  · intro i hi
    change ((accumulate (xs.headD 0) xs)[i]?.getD 0 : ℝ) = _
    rw [accumulate_step _ xs i (by omega), Int.cast_add]
    rfl

/-- The checker computes the same values as the real residual definition. -/
theorem numerators_correct (p q : Int) (hq : 0 < q) (n k : Nat) (hk : k < n+2) :
    ((numerators p q n)[k]?.getD 0 : ℝ) = (q : ℝ) * residual ((p : ℝ)/q) n k := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  induction n generalizing k with
  | zero =>
      have hh : k = 0 ∨ k = 1 := by omega
      rcases hh with rfl | rfl <;> simp [numerators, residual, gould, bell, rows] <;>
        field_simp
  | succ n ih =>
      have s := numerator_step p q n
      have r := residual_triangle ((p : ℝ)/q) n
      have aux (d : Nat) (hd : d ≤ n+2) :
          ((numerators p q (n+1))[n+2-d]?.getD 0 : ℝ) =
          (q : ℝ) * residual ((p : ℝ)/q) (n+1) (n+2-d) := by
        induction d with
        | zero =>
            simp only [Nat.sub_zero]
            have hs := s.1
            dsimp only at hs
            rw [hs, r.1, ih 0 (by omega)]
        | succ d id =>
            let j := n+2-(d+1)
            have hj : j < n+2 := by dsimp [j]; omega
            have hj' : j+1 = n+2-d := by dsimp [j]; omega
            change ((numerators p q (n+1))[j]?.getD 0 : ℝ) = _
            have hs := s.2 j hj
            dsimp only at hs
            rw [hs, show residual ((p : ℝ)/q) (n+1) (n+2-(d+1)) = _ from r.2 j hj,
              hj', id (by omega), ih j hj, mul_add]
      simpa [show n+2-(n+2-k) = k by omega] using aux (n+2-k) (by omega)

/-- Strict signs on one whole row give a strict enclosure of the critical slope. -/
theorem single_row_enclosure (n : Nat) (L U : ℝ)
    (hL : ∀ k < n+2, 0 < residual L n k)
    (hU : ∀ k < n+2, residual U n k < 0) :
    L < GouldThreshold.critical ∧ GouldThreshold.critical < U := by
  obtain ⟨⟨i,hi,hineg⟩,⟨j,hj,hjpos⟩,_⟩ := critical_signs n
  have hiL := hL i hi
  have hjU := hU j hj
  simp only [residual] at hiL hjU hineg hjpos
  exact ⟨lt_of_mul_lt_mul_right (by linarith : L * bell n i < GouldThreshold.critical * bell n i)
    (bell_pos n i hi).le, lt_of_mul_lt_mul_right
    (by linarith : GouldThreshold.critical * bell n j < U * bell n j) (bell_pos n j hj).le⟩

/-- To certify a rational bracket it suffices to check two lists of integers. -/
theorem rational_enclosure (n : Nat) (p q u v : Int) (hq : 0 < q) (hv : 0 < v)
    (hL : ∀ z ∈ numerators p q n, 0 < z)
    (hU : ∀ z ∈ numerators u v n, z < 0) :
    (p : ℝ)/q < GouldThreshold.critical ∧ GouldThreshold.critical < (u : ℝ)/v := by
  apply single_row_enclosure n
  · intro k hk
    have hkn : k < (numerators p q n).length := by simpa [numerators_length] using hk
    have hval := hL _ (List.getElem_mem (l := numerators p q n) (n := k) hkn)
    have hr := numerators_correct p q hq n k hk
    simp only [List.getElem?_eq_getElem hkn, Option.getD_some] at hr
    have hm : 0 < (q : ℝ) * residual ((p : ℝ)/q) n k := hr ▸ (by exact_mod_cast hval)
    exact pos_of_mul_pos_right hm (by exact_mod_cast hq.le)
  · intro k hk
    have hkn : k < (numerators u v n).length := by simpa [numerators_length] using hk
    have hval := hU _ (List.getElem_mem (l := numerators u v n) (n := k) hkn)
    have hr := numerators_correct u v hv n k hk
    simp only [List.getElem?_eq_getElem hkn, Option.getD_some] at hr
    have hm : (v : ℝ) * residual ((u : ℝ)/v) n k < 0 := hr ▸ (by exact_mod_cast hval)
    exact neg_of_mul_neg_right hm (by exact_mod_cast hv.le)

set_option maxRecDepth 65536 in
/-- A self-contained, kernel-reducible eight-decimal-place certificate from printed row 20. -/
theorem critical_eight_decimals :
    (59634736 : ℝ) / 100000000 < GouldThreshold.critical ∧
    GouldThreshold.critical < (59634737 : ℝ) / 100000000 :=
  rational_enclosure 18 59634736 100000000 59634737 100000000
    (by decide) (by decide) (by decide) (by decide)

end KnuthGould
