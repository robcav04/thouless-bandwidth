import HarperSquare.FoldProofs.ReferenceFinite
import HarperSquare.FoldProofs.ReciprocalTest
import HarperSquare.FoldProofs.ReferenceEdges

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem reference_integrable_band : IntegrableOn M closedBand := by
  obtain ⟨C,hC,hlog⟩ := logarithmic_bound
  have hi := (shifted_rpow_integrable (-1/4) (by norm_num)).const_mul (5*C)
  have ha : ∀ᵐ x ∂volume.restrict closedBand, x ∈ band := by
    rw [← Measure.restrict_congr_set (show band =ᵐ[volume] closedBand from Ioo_ae_eq_Icc)]
    exact ae_restrict_mem measurableSet_Ioo
  apply hi.mono' reference_stronglyMeasurable.aestronglyMeasurable
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs]
  have ht : 0 < 1-|x| := sub_pos.mpr (abs_lt.mpr hx)
  have ht1 : 1-|x| ≤ 1 := by linarith [abs_nonneg x]
  have hb := (hlog x hx).trans (mul_le_mul_of_nonneg_left
    (logarithmic_quarter_power_bound (1-|x|) ht ht1) hC.le)
  have he : (1-|x|)^(-1/4:ℝ) ≤ (1-x)^(-1/4:ℝ)+(1+x)^(-1/4:ℝ) := by
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith [hx.1]) _)
    · rw [abs_of_neg (lt_of_not_ge hx0),sub_neg_eq_add]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith [hx.2]) _)
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5*C)])

end HarperSquare.FoldProofs
