import HarperSquare.ProveResults.RateRadialSeries

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma circleAverage_haar (H : ℂ → ℂ) (hH : ContinuousOn H (Metric.sphere 0 1)) :
    Real.circleAverage H 0 1 =
      ∫ k : Circle, H (fourier 1 k) ∂AddCircle.haarAddCircle := by
  have hc : Continuous (fun k : Circle => H (fourier 1 k)) :=
    hH.comp_continuous (fourier 1).continuous
      (fun k => by simp [Metric.mem_sphere, dist_zero_right, fourier_point_norm])
  rw [← uniform_eq_haar, integral_map (by fun_prop : Measurable (fun k : ℝ => (k:Circle))).aemeasurable
    hc.aestronglyMeasurable]
  simp only [fourier_phase, Int.cast_one, one_mul]
  rw [wrapProbability, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), Real.circleAverage,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  simp [circleMap, phase]

/-- Step 3: the Poisson representation for the radial density. -/
lemma radial_poisson_identity (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (a : ℝ) (ha : 0 ≤ a ∧ a < 1)
    (d : ℝ) (hd : |d| < 1) :
    (∫ k : Circle, poissonKernel 0 (d:ℂ) (fourier 1 k)*
      (radialMap F hF a ha k).re ∂AddCircle.haarAddCircle) = (F ((a:ℂ)*d)).re := by
  have hscaled : AnalyticOnNhd ℂ (fun z : ℂ => F ((a:ℂ)*z)) (Metric.closedBall 0 1) := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa using hz
    have hm : (a:ℂ)*z ∈ Metric.ball (0:ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_right ha.1 hn).trans_lt ha.2
    exact (hF _ hm).comp (analyticAt_const.mul analyticAt_id)
  have hdc : DiffContOnCl ℂ (fun z : ℂ => F ((a:ℂ)*z)) (Metric.ball 0 1) :=
    hscaled.differentiableOn.diffContOnCl_ball (by exact subset_rfl)
  have hp := hdc.circleAverage_poissonKernel_smul
    (show (d:ℂ) ∈ Metric.ball (0:ℂ) 1 by simpa using hd)
  have hk : ContinuousOn (fun z : ℂ => poissonKernel 0 (d:ℂ) z) (Metric.sphere 0 1) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    have hne : z-(d:ℂ) ≠ 0 := by
      intro he
      have he' := congrArg norm (sub_eq_zero.mp he)
      simp only [Complex.norm_real, Real.norm_eq_abs] at he'
      linarith
    unfold poissonKernel
    simp only [sub_zero]
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_id.norm.pow 2).sub continuousAt_const).div
      ((continuousAt_id.sub continuousAt_const).norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have hc : ContinuousOn (fun z : ℂ => poissonKernel 0 (d:ℂ) z • F ((a:ℂ)*z))
      (Metric.sphere 0 1) :=
    hk.smul (hscaled.continuousOn.mono Metric.sphere_subset_closedBall)
  change Real.circleAverage (fun z : ℂ => poissonKernel 0 (d:ℂ) z • F ((a:ℂ)*z)) 0 1 =
    F ((a:ℂ)*d) at hp
  rw [circleAverage_haar _ hc] at hp
  have hi : Integrable (fun k : Circle => poissonKernel 0 (d:ℂ) (fourier 1 k) •
      F ((a:ℂ)*fourier 1 k)) AddCircle.haarAddCircle := by
    exact circle_integrable AddCircle.haarAddCircle
      ⟨_,hc.comp_continuous (fourier 1).continuous (by intro k; simp [Metric.mem_sphere,
        dist_zero_right, fourier_point_norm])⟩
  have hr := congrArg Complex.re hp
  calc
    _ = ∫ k : Circle, (poissonKernel 0 (d:ℂ) (fourier 1 k) •
        F ((a:ℂ)*fourier 1 k)).re ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with k
      simp only [radialMap, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] <;> rfl
    _ = (∫ k : Circle, poissonKernel 0 (d:ℂ) (fourier 1 k) •
        F ((a:ℂ)*fourier 1 k) ∂AddCircle.haarAddCircle).re := integral_re hi
    _ = _ := hr

end HarperSquare.ProveResults
