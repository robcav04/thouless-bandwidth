import HarperSquare.BandLaw

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

/-- Appendix B, walk bandwidth proof, Step 1: sum angular arc lengths
using the already established angular coarea identity. -/
lemma angular_band_coarea (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    (2*f.q : ℝ)/|Real.sin k| *
      (volume {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧
        |(D f (rapidity k) (phase θ)).re| ≤ 4}).toReal =
      ∫ t in (-4 : ℝ)..4, R f k t := by
  let Φ : ℝ → ℝ := closedBand.indicator (fun _ => 1)
  have hΦ : Measurable Φ := measurable_const.indicator measurableSet_Icc
  have hc := FoldProofs.phaseScan_test f k hk Φ hΦ
  have hleft : (∫ s, Φ s * FoldProofs.phaseDensity f k s) =
      ∫ s in closedBand, FoldProofs.phaseDensity f k s := by
    rw [← MeasureTheory.integral_indicator (s := closedBand)
      (f := FoldProofs.phaseDensity f k) (μ := volume)
      (show MeasurableSet closedBand from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ closedBand <;> simp [Φ, hs]
  let S : Set ℝ := {θ | |(D f (rapidity k) (phase θ)).re| ≤ 4}
  have hS : MeasurableSet S := by
    have hcont : Continuous (FoldProofs.scanLevel f k) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (FoldProofs.scanLevel_analytic f k θ).continuousAt
    have he : S = (FoldProofs.scanLevel f k) ⁻¹' closedBand := by
      ext θ
      simp only [S, mem_setOf_eq, mem_preimage, closedBand, mem_Icc,
        FoldProofs.scanLevel, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [he]
    exact hcont.measurable measurableSet_Icc
  have hright : (∫ θ in (0 : ℝ)..2*Real.pi, Φ (FoldProofs.scanLevel f k θ)) =
      (volume {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧
        |(D f (rapidity k) (phase θ)).re| ≤ 4}).toReal := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have he : (fun θ => Φ (FoldProofs.scanLevel f k θ)) = S.indicator (fun _ => 1) := by
      funext θ
      have hi : FoldProofs.scanLevel f k θ ∈ closedBand ↔ θ ∈ S := by
        simp only [S, mem_setOf_eq, closedBand, mem_Icc, FoldProofs.scanLevel, abs_le]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      simp only [Φ, indicator, hi]
    rw [he, integral_indicator_const (1 : ℝ) hS]
    simp only [smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply hS]
    congr 2
    ext θ
    simp only [S, mem_inter_iff, mem_setOf_eq, and_comm]
  rw [hleft, hright] at hc
  have hband : (∫ s in closedBand, FoldProofs.phaseDensity f k s) =
      ∫ s in (-1 : ℝ)..1, R f k (4*s) := by
    rw [interval_integral_eq_closedBand]
    apply integral_congr_ae
    filter_upwards [volume_closedBand_ae_band] with s hs
    exact FoldProofs.phaseDensity_band f k hk s hs
  rw [hband] at hc
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (f := R f k) (a := (-1 : ℝ)) (b := 1) 4
  norm_num only [mul_neg, mul_one, smul_eq_mul] at hscale
  rw [← hscale, hc]
  ring

end HarperSquare.ProveResults
