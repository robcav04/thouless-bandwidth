import HarperSquare.FoldProofs.ScanKernel

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

def bandResponse (f : Flux) (p : ℝ×ℝ) : ℝ := by
  classical
  exact if p.2 ∈ band then R f p.1 (4*p.2) else 0

theorem bandResponse_measurable (f : Flux) : Measurable (bandResponse f) := by
  classical
  have hc : ContinuousOn (fun p : ℝ×ℝ => R f p.1 (4*p.2)) {p | p.2 ∈ band} := by
    intro p hp
    have ht : |4*p.2|<4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hp]
    have hbase : ContinuousAt (fun kt : ℝ×ℝ => R f kt.1 kt.2) (p.1,4*p.2) :=
      (prop7.analytic f p.1 (4*p.2) ht).continuousAt
    exact (hbase.comp (f := fun q : ℝ×ℝ => (q.1,4*q.2))
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousAt).continuousWithinAt
  change Measurable ({p : ℝ×ℝ | p.2 ∈ band}.piecewise
    (fun p => R f p.1 (4*p.2)) (fun _ => (0:ℝ)))
  exact hc.measurable_piecewise continuousOn_const (measurable_snd measurableSet_Ioo)

theorem R_momentum_integrable (f : Flux) (s : ℝ) (hs : s ∈ band) :
    Integrable (fun k => R f k (4*s)) momentumMeasure := by
  have ht : |4*s|<4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hs]
  have hc : Continuous (fun k => R f k (4*s)) := continuous_iff_continuousAt.mpr fun k => by
    have hb : ContinuousAt (fun kt : ℝ×ℝ => R f kt.1 kt.2) (k,4*s) := (prop7.analytic f k (4*s) ht).continuousAt
    exact hb.comp (f := fun k : ℝ => (k,4*s)) (continuous_id.prodMk continuous_const).continuousAt
  unfold momentumMeasure
  exact (hc.intervalIntegrable (0:ℝ) (2*Real.pi)).1.smul_measure (by
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))

theorem R_mean_lintegral (f : Flux) (hmean : ∀ x ∈ band, B f 0 (4*x)=(M x:ℂ))
    (s : ℝ) (hs : s ∈ band) :
    (∫⁻ k, ENNReal.ofReal (R f k (4*s)) ∂momentumMeasure)=ENNReal.ofReal (M s) := by
  have hn : ∀ᵐ k ∂momentumMeasure, 0 ≤ R f k (4*s) := momentum_running_ae.mono fun k hk => by
    rw [← phaseDensity_band f k hk s hs]
    exact phaseDensity_nonnegative f k s
  rw [← ofReal_integral_eq_lintegral_ofReal (R_momentum_integrable f s hs) hn,
    ← B_zero_mean f s,hmean s hs,Complex.ofReal_re]

theorem phaseScan_band_measure (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    (phaseScan f k).restrict band=densityMeasure (fun s => bandResponse f (k,s)) := by
  rw [phaseScan_coarea f k hk]
  have he : (fun s => ENNReal.ofReal (bandResponse f (k,s)))=
      band.indicator (fun s => ENNReal.ofReal (phaseDensity f k s)) := by
    funext s
    by_cases hs : s ∈ band
    · simp only [bandResponse,hs,ite_true,indicator_of_mem hs,phaseDensity_band f k hk s hs]
    · simp only [bandResponse,hs,ite_false,indicator_of_notMem hs,ENNReal.ofReal_zero]
  unfold densityMeasure
  rw [he,withDensity_indicator (show MeasurableSet band from measurableSet_Ioo),
    restrict_withDensity (show MeasurableSet band from measurableSet_Ioo)]

theorem averagedPhaseScan_band (f : Flux)
    (hmean : ∀ x ∈ band, B f 0 (4*x)=(M x:ℂ)) :
    (averagedPhaseScan f).restrict band=(densityMeasure wholeProfile).restrict band := by
  classical
  ext t ht
  have hband : MeasurableSet band := measurableSet_Ioo
  rw [Measure.restrict_apply ht,averagedPhaseScan,Measure.bind_apply (ht.inter hband)
    (phaseScan_measurable f).aemeasurable]
  change (∫⁻ k, phaseScan f k (t ∩ band) ∂momentumMeasure)=_
  have he : (∫⁻ k, phaseScan f k (t ∩ band) ∂momentumMeasure)=
      ∫⁻ k, (∫⁻ s in t, ENNReal.ofReal (bandResponse f (k,s))) ∂momentumMeasure := by
    apply lintegral_congr_ae
    filter_upwards [momentum_running_ae] with k hk
    rw [← Measure.restrict_apply ht,phaseScan_band_measure f k hk,densityMeasure,withDensity_apply _ ht]
  rw [he,lintegral_lintegral_swap (by
    exact (bandResponse_measurable f).ennreal_ofReal.aemeasurable)]
  rw [Measure.restrict_apply ht,densityMeasure,withDensity_apply _ (ht.inter hband)]
  rw [inter_comm t band,← Measure.restrict_restrict hband,← lintegral_indicator hband]
  apply setLIntegral_congr_fun ht
  intro s hs
  by_cases hsb : s ∈ band
  · simp only [bandResponse,hsb,ite_true,indicator_of_mem hsb,wholeProfile,ite_eq_left (abs_lt.mpr hsb)]
    exact R_mean_lintegral f hmean s hsb
  · simp only [bandResponse,hsb,ite_false,ENNReal.ofReal_zero,lintegral_zero,indicator_of_notMem hsb]

end HarperSquare.FoldProofs
