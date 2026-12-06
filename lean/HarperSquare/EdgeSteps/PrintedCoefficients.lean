import HarperSquare.EdgeSteps.PrintedDiskMajorant

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.EdgeSteps
open ProveResults

/-- Equation (9.2), retaining all degrees through N and both printed
q-dependent bounds. The degree-zero coefficient is included as a
harmless convenience; the displayed assertion is its restriction to n≥1. -/
lemma sharp_disk_data (f : Flux) (N : ℕ)
    (hpower : (160*Lambda f)^(2*N) ≤ (f.q:ℝ)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → 0 < (F z).re) ∧ F 0 = 1 ∧
      (∀ d : ℝ, |d| < 1 → F (d:ℂ) = (g f (diskLevel d):ℝ)) ∧
      (∀ n : ℕ, n ≤ N →
        ‖diskCoefficient (F-referenceDisk) n‖ ≤ (160*Lambda f)^n/(f.q:ℝ) ∧
        (160*Lambda f)^n/(f.q:ℝ) ≤ (Real.sqrt (f.q:ℝ))⁻¹) := by
  obtain ⟨Υ,hA,hP,hu,ht,hreal,hzero,hg,hcoef,hseries⟩ := Preprint.cauchy_positive_response f
  let F : ℂ → ℂ := fun d => Υ (complexDiskLevel d)
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 1) := by
    intro d hd
    have hn : ‖d‖ < 1 := by simpa using hd
    exact (hA _ (complexDiskLevel_slit d hn)).comp
      ((analyticAt_const.mul analyticAt_id).div
        (analyticAt_const.add (analyticAt_id.pow 2)) (complexDiskLevel_denominator d hn))
  refine ⟨F,hF,fun d hd => hP _ (complexDiskLevel_slit d hd),?_,?_,?_⟩
  · simpa [F,complexDiskLevel] using hzero
  · intro d hd
    dsimp [F]
    rw [complexDiskLevel_real]
    exact hreal _ (diskLevel_mem d hd)
  · intro n hn
    have hL := Lambda_one_le f
    have hLp : 0 < Lambda f := by linarith
    have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
    let b := 160*Lambda f
    let r := b⁻¹
    have hb : 1 < b := by dsimp [b]; linarith
    have hr : 0 < r := by dsimp [r]; positivity
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hb
    have hdiff : AnalyticOnNhd ℂ (F-referenceDisk) (Metric.ball 0 1) :=
      hF.sub referenceDisk_analytic
    have hc := diskCoefficient_cauchy (F-referenceDisk) hdiff r (1/(f.q:ℝ)) hr hr1
      (by
        intro z hz
        change ‖Υ (complexDiskLevel z)-referenceDisk z‖ ≤ _
        rw [referenceDisk_eq_level]
        exact level_difference_one_div_q f Υ hA hreal _
          (printed_level_radius f z (by simpa [r,b] using hz.le))) n
    have hfirst : ‖diskCoefficient (F-referenceDisk) n‖ ≤ b^n/(f.q:ℝ) := by
      apply hc.trans_eq
      dsimp [r]
      rw [inv_pow,div_inv_eq_mul]
      ring
    have hsq : (b^n)^2 ≤ (f.q:ℝ) := by
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hb.le (by omega : n*2 ≤ 2*N)).trans hpower
    have hs : 0 < Real.sqrt (f.q:ℝ) := Real.sqrt_pos.mpr hq
    have hs2 := Real.sq_sqrt hq.le
    have hbroot : b^n ≤ Real.sqrt (f.q:ℝ) := by nlinarith [pow_nonneg (by linarith : 0 ≤ b) n]
    refine ⟨hfirst,?_⟩
    apply (div_le_iff₀ hq).mpr
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_right hbroot hs.le
    nlinarith

/-- Equation (9.2), with exactly its printed positive-degree range. -/
theorem printed_disk_coefficients (f : Flux) (N : ℕ)
    (hpower : (160*Lambda f)^(2*N) ≤ (f.q:ℝ)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → 0 < (F z).re) ∧ F 0 = 1 ∧
      (∀ d : ℝ, |d| < 1 → F (d:ℂ) = (g f (diskLevel d):ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N →
        ‖diskCoefficient (F-referenceDisk) n‖ ≤ (160*Lambda f)^n/(f.q:ℝ) ∧
        (160*Lambda f)^n/(f.q:ℝ) ≤ (Real.sqrt (f.q:ℝ))⁻¹) := by
  obtain ⟨F,hF,hP,h0,hr,hc⟩ := sharp_disk_data f N hpower
  exact ⟨F,hF,hP,h0,hr,fun n _ hn => hc n hn⟩

end HarperSquare.EdgeSteps
