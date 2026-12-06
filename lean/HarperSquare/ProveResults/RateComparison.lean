import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace HarperSquare.ProveResults

/-- Proposition 9.1, Step 3: compare the larger function's truncated
intensity from below and the smaller function's from above. This is the
single comparison in the preprint, before letting the radial parameter tend to 1. -/
lemma truncated_intensity_comparison (F G I J r e : ℝ) (hr : 0 ≤ r)
    (hFI : (1-r)^2*F ≤ I) (hIF : I ≤ (1+r)^2*F)
    (hGJ : (1-r)^2*G ≤ J) (hJG : J ≤ (1+r)^2*G)
    (hIJ : |I-J| ≤ e) :
    (1-r)^2*|F-G| ≤ 4*r*G + e := by
  have hh := abs_le.mp hIJ
  rcases le_total F G with hFG | hGF
  · rw [abs_of_nonpos (sub_nonpos.mpr hFG)]
    have hdiff : 0 ≤ r*(G-F) := mul_nonneg hr (sub_nonneg.mpr hFG)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hGF)]
    nlinarith

end HarperSquare.ProveResults

