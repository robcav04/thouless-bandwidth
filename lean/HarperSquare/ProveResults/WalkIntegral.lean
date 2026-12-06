import HarperSquare.ProveResults.WalkBounds

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma integral_band_eq (h : ℝ → ℝ) :
    (∫ x in band, h x) = ∫ x in (-1:ℝ)..1, h x := by
  rw [interval_integral_eq_closedBand]
  rw [Measure.restrict_congr_set
    (show band =ᵐ[volume] closedBand from Ioo_ae_eq_Icc)]

def integratedScan (f : Flux) (k : ℝ) : ℝ := 4 * ∫ x in band, R f k (4*x)

lemma integratedScan_interval (f : Flux) (k : ℝ) :
    integratedScan f k = ∫ t in (-4:ℝ)..4, R f k t := by
  rw [integratedScan, integral_band_eq]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := R f k) (a := (-1:ℝ)) (b := 1) 4
  simpa only [smul_eq_mul, mul_neg, mul_one] using h

lemma scan_measurable_level (f : Flux) (k : ℝ) :
    AEStronglyMeasurable (fun x => R f k (4*x)) (volume.restrict band) := by
  have hc : ContinuousOn (fun x => R f k (4*x)) band := by
    intro x hx
    have ht : |4*x| < 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith [abs_lt.mpr hx]
    exact ((prop7.analytic f k (4*x) ht).continuousAt.comp
      (f := fun y : ℝ => (k,4*y))
      (continuous_const.prodMk (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

lemma density_integrable_open_band (f : Flux) : IntegrableOn (g f) band := by
  have he : volume.restrict band = volume.restrict closedBand :=
    Measure.restrict_congr_set (show band =ᵐ[volume] closedBand from Ioo_ae_eq_Icc)
  rw [IntegrableOn, he]
  exact density_integrable_band f

lemma reference_integrable_open_band : IntegrableOn M band := by
  have he : volume.restrict band = volume.restrict closedBand :=
    Measure.restrict_congr_set (show band =ᵐ[volume] closedBand from Ioo_ae_eq_Icc)
  rw [IntegrableOn, he]
  exact reference_integrable_band

lemma reflected_density_integrable (f : Flux) :
    IntegrableOn (fun x => g f (-x)) band := by
  have hi := (IntervalIntegrable.iff_comp_neg (f := g f) (a := (-1:ℝ)) (b := 1)).mp
    (density_intervalIntegrable f)
  have hi' : IntervalIntegrable (fun x => g f (-x)) volume (-1) 1 := by
    simpa only [neg_neg] using hi.symm
  have hc := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hi'
  exact hc.mono_set Ioo_subset_Icc_self

/-- Appendix B, Step 1: Tonelli, followed by the exact momentum mean. -/
lemma integratedScan_mean (f : Flux) :
    (∫ k, integratedScan f k ∂FoldProofs.momentumMeasure) = target := by
  let F := FoldProofs.bandResponse f
  have hm : AEStronglyMeasurable F
      (FoldProofs.momentumMeasure.prod (volume.restrict band)) :=
    (FoldProofs.bandResponse_measurable f).aestronglyMeasurable
  have hinner (x : ℝ) (hx : x ∈ band) :
      (∫ k, F (k,x) ∂FoldProofs.momentumMeasure) = M x := by
    simp only [F, FoldProofs.bandResponse, hx, if_true]
    rw [← FoldProofs.B_zero_mean, mean_interface.mean f x hx, Complex.ofReal_re]
  have hnorm (x : ℝ) (hx : x ∈ band) :
      (∫ k, ‖F (k,x)‖ ∂FoldProofs.momentumMeasure) = M x := by
    rw [← hinner x hx]
    apply integral_congr_ae
    filter_upwards with k
    simp only [F, FoldProofs.bandResponse, hx, if_true, Real.norm_eq_abs,
      abs_of_nonneg (scan_nonnegative f x hx k)]
  have hF : Integrable F (FoldProofs.momentumMeasure.prod (volume.restrict band)) := by
    apply (integrable_prod_iff' hm).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simpa only [F, FoldProofs.bandResponse, hx, if_true] using
        FoldProofs.R_momentum_integrable f x hx
    · apply reference_integrable_open_band.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hnorm x hx).symm
  have hfub := integral_integral_swap (f := fun k x => F (k,x)) hF
  have hid (k : ℝ) : (∫ x in band, F (k,x)) = ∫ x in band, R f k (4*x) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change x ∈ band at hx
    simp only [F, FoldProofs.bandResponse, hx, if_true]
  simp_rw [hid] at hfub
  have hmean : (∫ x in band, ∫ k, F (k,x) ∂FoldProofs.momentumMeasure) = ∫ x in band, M x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    exact hinner
  rw [hmean] at hfub
  change (∫ k, 4*(∫ x in band, R f k (4*x)) ∂FoldProofs.momentumMeasure) = target
  rw [integral_const_mul, hfub, integral_band_eq]
  exact reference_band_integral

/-- Appendix B, Step 2: dominated convergence on the scaled level band. -/
lemma integratedScan_tendsto_zero (f : Flux) (bound : ℝ → ℝ)
    (hi : IntegrableOn bound band)
    (hb : ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ᵐ x ∂volume.restrict band,
      ‖R f k (4*x)‖ ≤ bound x) :
    Tendsto (integratedScan f) (𝓝[≠] (0:ℝ)) (𝓝 (bandwidth f)) := by
  have ht := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall (scan_measurable_level f)) hb hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hc := (scan_continuous_momentum f x hx).continuousAt.tendsto.mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [prop7.zero f x hx] using hc)
  have hmul := ht.const_mul 4
  rw [integral_band_eq, ← bandwidth_density] at hmul
  exact hmul

/-- Appendix B, end of Step 2: reciprocity and the level reflection. -/
lemma integratedScan_reflection (f : Flux) (k : ℝ) :
    integratedScan f (Real.pi-k) = integratedScan f k := by
  unfold integratedScan
  congr 1
  have he : (∫ x in band, R f (Real.pi-k) (4*x)) =
      ∫ x in band, R f k (4*(-x)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have ht : |4*x| < 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hx]
    simpa only [mul_neg] using prop7.exchange f k (4*x) ht
  rw [he, integral_band_eq, integral_band_eq]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (fun x => R f k (4*x)) (a := (-1:ℝ)) (b := 1))

end HarperSquare.ProveResults
