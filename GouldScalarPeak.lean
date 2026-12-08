import GouldPeakUpper
import GouldPeakLower
import Mathlib.Order.LiminfLimsup

/-! The sharp normalized logarithmic peak size on each signed subsequence. -/

namespace KnuthGould
open Filter Real Contour
open scoped Filter
noncomputable section

/-- Log of the first-column residual relative to its Bell number, on the
natural scaling for the peaks. Used on indices satisfying s * rho n > 0. -/
def scalarPeakValue (s : ℝ) (n : ℕ) : ℝ :=
  (log (n:ℝ))^2 / n * log (s * rho n / BellReference.scalar n)

/-- Positive peaks and negative troughs have the same sharp exponential
rate relative to the original Bell numbers. -/
theorem signed_scalar_peak_limsup {s : ℝ} (hs : |s| = 1) :
    Filter.limsup (scalarPeakValue s)
      (atTop ⊓ Filter.principal {n : ℕ | 0 < s * rho n}) = -(2*Real.pi^2) := by
  let f := atTop ⊓ Filter.principal {n : ℕ | 0 < s*rho n}
  let C := -(2*Real.pi^2)
  have hupper (b : ℝ) (hb : C < b) : ∀ᶠ n in f, scalarPeakValue s n < b :=
    eventually_inf_principal.mpr (PeakUpper.eventually_below hs hb)
  have hlower (b : ℝ) (hb : b < C) : ∃ᶠ n in f, b < scalarPeakValue s n :=
    frequently_inf_principal.mpr (frequently_atTop.mpr (PeakLower.signed_scalar_excursions hs hb))
  have hbound : f.IsBoundedUnder (· ≤ ·) (scalarPeakValue s) :=
    ⟨C+1,(hupper _ (by linarith)).mono (fun _ hn => hn.le)⟩
  have hcob : f.IsCoboundedUnder (· ≤ ·) (scalarPeakValue s) :=
    IsCoboundedUnder.of_frequently_ge ((hlower (C-1) (by linarith)).mono (fun _ hn => hn.le))
  exact le_antisymm ((limsup_le_iff hcob hbound).mpr hupper)
    ((le_limsup_iff hcob hbound).mpr hlower)

end
end KnuthGould
