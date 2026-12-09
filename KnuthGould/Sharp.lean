module

public import KnuthGould.Interlace
public import KnuthGould.Certificate

/-! # A sharp height crossing for the critical Gould row

The finite arithmetic uses signed integers. The certified row 27 encloses the
critical parameter tightly enough to decide four comparisons in row 18. -/

@[expose] public section

namespace KnuthGould
namespace Sharp

set_option maxRecDepth 65536 in
/-- Printed row 27 already supplies enough digits for the row-18 witness. -/
theorem critical_enclosure :
    (59634736232 : ℝ)/100000000000 ≤ GouldThreshold.critical ∧
    GouldThreshold.critical ≤ 59634736233/100000000000 := by
  obtain ⟨hl,hu⟩ := rational_enclosure 25 59634736232 100000000000 59634736233 100000000000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simpa using And.intro hl.le hu.le

private theorem upper_witness (k : Nat) (hk : k < 18)
    (hc : (375 * 100000000000 : Int) < (numerators 59634736233 100000000000 16)[k]?.getD 0) :
    0 < residual GouldThreshold.critical 16 k - 375 := by
  have v := numerators_correct 59634736233 100000000000 (by decide) 16 k hk
  have h : (375 * 100000000000 : ℝ) <
      (((numerators 59634736233 100000000000 16)[k]?.getD 0 : Int) : ℝ) := by exact_mod_cast hc
  rw [v] at h
  have m := mul_le_mul_of_nonneg_right critical_enclosure.2 (bell_pos 16 k hk).le
  simp only [residual, Int.cast_ofNat] at h ⊢
  linarith only [h,m]

private theorem lower_witness (k : Nat) (hk : k < 18)
    (hc : (numerators 59634736232 100000000000 16)[k]?.getD 0 < (375 * 100000000000 : Int)) :
    residual GouldThreshold.critical 16 k - 375 < 0 := by
  have v := numerators_correct 59634736232 100000000000 (by decide) 16 k hk
  have h : (((numerators 59634736232 100000000000 16)[k]?.getD 0 : Int) : ℝ) <
      (375 * 100000000000 : ℝ) := by exact_mod_cast hc
  rw [v] at h
  have m := mul_le_mul_of_nonneg_right critical_enclosure.1 (bell_pos 16 k hk).le
  simp only [residual, Int.cast_ofNat] at h ⊢
  linarith only [h,m]

private def witness : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 16
  | _ => 17

set_option maxRecDepth 65536 in
/-- At height 375 on printed row 18, columns 1, 2, 17, 18 have signs +, −, +, −. -/
theorem critical_three_crossings :
    Crosses 18 3 (fun k => residual GouldThreshold.critical 16 k - 375) := by
  refine ⟨witness, fun i => i % 2 == 0, ?_, ?_⟩
  · intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ⟨by decide, upper_witness 0 (by decide) (by decide +kernel)⟩
    · exact ⟨by decide, lower_witness 1 (by decide) (by decide +kernel)⟩
    · exact ⟨by decide, upper_witness 16 (by decide) (by decide +kernel)⟩
    · exact ⟨by decide, lower_witness 17 (by decide) (by decide +kernel)⟩
  · intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide

private theorem row_three_not_alternating :
    ¬ Crosses 3 2 (residual GouldThreshold.critical 1) := by
  let t := GouldThreshold.critical
  have bound := critical_enclosure.2
  change t ≤ _ at bound
  have st := residual_triangle t 0
  have r1 : residual t 1 1 = 2-3*t := by
    rw [st.2 1 (by decide), st.1]
    norm_num [residual, gould, bell, rows]
    ring
  have r0 : residual t 1 0 = 3-5*t := by
    rw [st.2 0 (by decide), r1]
    norm_num [residual, gould, bell, rows]
    ring
  intro H
  obtain ⟨p, sign, points, chain⟩ := H
  obtain ⟨u,e⟩ := chain 0 (by decide)
  obtain ⟨v,_⟩ := chain 1 (by decide)
  change p 0 < p 1 at u
  change p 1 < p 2 at v
  have w := (points 2 (by decide)).1
  have p0 : p 0 = 0 := by omega
  have p1 : p 1 = 1 := by omega
  have a := (points 0 (by decide)).2
  have b := (points 1 (by decide)).2
  change sign 1 = !(sign 0) at e
  change StrictSide (sign 0) (residual t 1 (p 0)) at a
  change StrictSide (sign 1) (residual t 1 (p 1)) at b
  rw [p0,r0] at a
  rw [p1,r1,e] at b
  cases he : sign 0 <;> simp [he, StrictSide] at a b <;> linarith

/-- At the Euler–Gompertz slope, the shortest candidate row (printed `d+4`)
cannot attain the universal polynomial bound, for any degree `d`. -/
theorem critical_minimum_row_obstruction (P : Polynomial ℝ) :
    ¬ Crosses (P.natDegree+4) (P.natDegree+3)
      (fun k => residual GouldThreshold.critical (P.natDegree+2) k - P.eval (k : ℝ)) := by
  intro H
  let d := P.natDegree
  have H' : Crosses (1+(d+1)+2) ((d+1)+2)
      (fun k => residual GouldThreshold.critical (1+(d+1)) k - P.eval (k : ℝ)) := by
    rw [show 1+(d+1) = d+2 by omega]
    exact H
  apply row_three_not_alternating
  apply (pull_crossings (residual_triangle _) 1 (d+1) 2 (fun k => P.eval (k:ℝ)) H').congrOn
  intro k _
  rw [rowDiff_cast_iter (d+1) (fun x : ℝ => P.eval x) k,
      P.fwdDiff_iter_degree_add_one_eq_zero]
  simp

end Sharp
end KnuthGould
