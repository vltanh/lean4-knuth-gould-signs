module

public import KnuthGould.ArcLoss

/-! Real inequalities for normalizing the three errors in the upper contour. -/

@[expose] public section
namespace KnuthGould.ArcNormalize
open Real
noncomputable section

def outerBound (r g D : ℝ) := 1+r+π+(r+π)*exp (max 1 (g-D))

theorem bounds {r g D c : ℝ} (hr : 0 ≤ r) (hg : r^2+1 ≤ g) (hD : r^2 ≤ D)
    (hc : c = 2*π*exp g) :
    1 ≤ c*exp (-(r^2)) ∧ outerBound r g D ≤ 2*(1+r+π)*(c*exp (-(r^2))) := by
  have he : exp (g-r^2) ≤ c*exp (-(r^2)) := by
    rw [sub_eq_add_neg,exp_add,hc]
    nlinarith [mul_nonneg (by linarith [Real.two_le_pi] : 0 ≤ 2*π-1)
      (mul_nonneg (exp_pos g).le (exp_pos (-(r^2))).le)]
  have he1 : 1 ≤ c*exp (-(r^2)) :=
    (Real.one_le_exp (by linarith : 0 ≤ g-r^2)).trans he
  have he2 := (exp_le_exp.mpr (max_le (by linarith : 1 ≤ g-r^2) (by linarith : g-D ≤ g-r^2))).trans he
  refine ⟨he1,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 1+r+π)
  have h₂ := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ r+π)
  unfold outerBound
  nlinarith [mul_nonneg (show 0 ≤ c by rw [hc]; positivity) (exp_pos (-(r^2))).le]

theorem normalize {r c d t L M A E v : ℝ} (hr : 1 ≤ r) (hc : 0 < c) (ht : 0 < t)
    (hd : 1/t ≤ d) (hL : 0 ≤ L) (hL' : L ≤ 1) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hc' : 1 ≤ c*exp (-(r^2))) (hM' : M ≤ 2*(1+r+π)*(c*exp (-(r^2))))
    (hv : v ≤ M*(π-2*L)+(1+r+π)*(2*L)+c*A)
    (hA : A ≤ E*(1/t)) :
    v/(c*d) ≤ (2*π+2)*(1+r+π)*t*exp (-(r^2)) + E := by
  have hdpos := (one_div_pos.mpr ht).trans_le hd
  have htd : 1 ≤ t*d := by
    have h := (div_le_iff₀ ht).mp hd
    linarith
  let P := 1+r+π
  let w := exp (-(r^2))
  have hP : 0 ≤ P := by dsimp [P]; linarith [Real.pi_pos]
  have hw : 0 ≤ w := (exp_pos _).le
  have hout : M*(π-2*L) ≤ (2*P*(c*w))*π := by
    exact (mul_le_mul_of_nonneg_left (by linarith) hM).trans
      (mul_le_mul_of_nonneg_right hM' Real.pi_pos.le)
  have hcen : P*(2*L) ≤ 2*P*(c*w) := by
    calc
      _ ≤ P*2 := mul_le_mul_of_nonneg_left (by linarith) hP
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc' (by linarith : 0 ≤ 2*P)]
  have hloc : c*A ≤ E*(c*d) := by
    have hh := mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hd hE)) hc.le
    linarith
  have hmain : (2*π+2)*P*(c*w) ≤ ((2*π+2)*P*t*w)*(c*d) := by
    have h := mul_le_mul_of_nonneg_left htd
      (by positivity : 0 ≤ (2*π+2)*P*(c*w))
    linarith
  apply (div_le_iff₀ (mul_pos hc hdpos)).mpr
  change v ≤ ((2*π+2)*P*t*w + E)*(c*d)
  change v ≤ M*(π-2*L)+P*(2*L)+c*A at hv
  linarith

end
end KnuthGould.ArcNormalize
