import HarperSquare.ProveSiteRes.HeightIntegral
import HarperSquare.FoldProofs.ReferenceContinuity
import HarperSquare.FoldProofs.TangentIntegral

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem height_integrand_integrable :
    IntervalIntegrable (fun s : ℝ => M (s/4)/4) volume 0 4 := by
  have hm : IntervalIntegrable M volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr
      (FoldProofs.reference_integrable_band.mono_set (by
        unfold closedBand; exact Icc_subset_Icc (by norm_num) le_rfl))
  have hh := hm.comp_mul_right (c := (1/4:ℝ))
  norm_num only [zero_div,one_div_div] at hh
  convert hh.div_const 4 using 1 <;> simp [div_eq_mul_inv]

theorem height_hasDerivAt (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    HasDerivAt height (M (t/4)/4) t := by
  have hi : IntervalIntegrable (fun s : ℝ => M (s/4)/4) volume 0 t :=
    height_integrand_integrable.mono_set (by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 4),uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl ht4.le)
  have hc : ContinuousAt (fun s : ℝ => M (s/4)/4) t :=
    ((FoldProofs.reference_continuousAt (t/4) (by
      constructor <;> linarith)).comp (f := fun s : ℝ => s/4) (x := t)
        (continuousAt_id.div_const 4)).div_const 4
  have hm₀ : StronglyMeasurable (fun s : ℝ => M (s/4)) :=
    FoldProofs.reference_stronglyMeasurable.comp_measurable
      (show Measurable (fun s : ℝ => s/4) from by fun_prop)
  have hm : StronglyMeasurable (fun s : ℝ => M (s/4)/4) := by
    simpa only [div_eq_mul_inv] using hm₀.mul_const (4:ℝ)⁻¹
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurableAtFilter hc
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht ht4] with s hs
  exact height_integral s hs.1.le hs.2.le

/-- A.2 Step 2: evaluation of the primitive at the edge, using precisely
the reference Catalan integral from §3 and the scaling s=4x. -/
theorem height_edge : height 4 = 4*catalan/Real.pi := by
  have hm : IntervalIntegrable M volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr
      FoldProofs.reference_integrable_band
  have hleft : IntervalIntegrable M volume (-1) 0 := hm.mono_set (by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1),uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hright : IntervalIntegrable M volume 0 1 := hm.mono_set (by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1),uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have hn : (∫ x in (-1:ℝ)..0, M x) = ∫ x in (0:ℝ)..1, M x := by
    calc
      _ = ∫ x in (0:ℝ)..1, M (-x) := by rw [intervalIntegral.integral_comp_neg]; simp
      _ = _ := intervalIntegral.integral_congr (fun x _ => by simp [M,K,delta])
  have hcat := FoldProofs.reference_band_integral
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,hn,target] at hcat
  have hhalf : (∫ x in (0:ℝ)..1, M x) = 4*catalan/Real.pi := by linear_combination hcat/8
  rw [height_integral 4 (by norm_num) le_rfl,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div M (by norm_num : (4:ℝ) ≠ 0)]
  norm_num only [zero_div,div_self (by norm_num : (4:ℝ) ≠ 0),smul_eq_mul]
  rw [hhalf]
  ring

end HarperSquare.ProveSiteRes

