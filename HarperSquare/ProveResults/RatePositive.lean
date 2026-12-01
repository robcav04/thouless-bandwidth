import HarperSquare.ProveResults.RateComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal ComplexOrder
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def referenceDiskKernel (p : ℂ × ℂ) : ℂ :=
  (Complex.sqrt (1-(complexDiskLevel p.1)^2*(Complex.sin p.2)^2))⁻¹
def referenceDisk (d : ℂ) : ℂ :=
  ((2/Real.pi:ℝ):ℂ) * ∫ θ in (0:ℝ)..Real.pi/2, referenceDiskKernel (d,(θ:ℂ))

lemma referenceDiskKernel_analytic (d : ℂ) (hd : ‖d‖ < 1) (θ : ℝ) :
    AnalyticAt ℂ referenceDiskKernel (d,(θ:ℂ)) := by
  have hL : AnalyticAt ℂ (fun p : ℂ × ℂ => complexDiskLevel p.1) (d,(θ:ℂ)) :=
    (analyticAt_const.mul analyticAt_fst).div
      (analyticAt_const.add (analyticAt_fst.pow 2)) (complexDiskLevel_denominator d hd)
  have hsin : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.sin p.2) (d,(θ:ℂ)) :=
    Complex.analyticAt_sin.comp analyticAt_snd
  have hD : AnalyticAt ℂ (fun p : ℂ × ℂ => 1-(complexDiskLevel p.1)^2*(Complex.sin p.2)^2)
      (d,(θ:ℂ)) := analyticAt_const.sub ((hL.pow 2).mul (hsin.pow 2))
  have hdisc : (1-(complexDiskLevel d)^2*(Complex.sin (θ:ℂ))^2) ∈ Complex.slitPlane := by
    simpa only [referenceDiscriminant, ← Complex.ofReal_sin] using
      referenceDiscriminant_slit (complexDiskLevel d) (complexDiskLevel_slit d hd) θ
  have hS : AnalyticAt ℂ Complex.sqrt (1-(complexDiskLevel d)^2*(Complex.sin (θ:ℂ))^2) :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hdisc)
  have hne : Complex.sqrt (1-(complexDiskLevel d)^2*(Complex.sin (θ:ℂ))^2) ≠ 0 := by
    intro hh
    have hp := sqrt_re_positive_on_slit _ hdisc
    rw [hh] at hp
    norm_num at hp
  exact (AnalyticAt.comp (g := Complex.sqrt) (f := fun p : ℂ × ℂ =>
    1-(complexDiskLevel p.1)^2*(Complex.sin p.2)^2) hS hD).inv hne

lemma referenceDiskKernel_positive (d : ℂ) (hd : ‖d‖ < 1) (θ : ℝ) :
    0 < (referenceDiskKernel (d,(θ:ℂ))).re := by
  have hdisc : (1-(complexDiskLevel d)^2*(Complex.sin (θ:ℂ))^2) ∈ Complex.slitPlane := by
    simpa only [referenceDiscriminant, ← Complex.ofReal_sin] using
      referenceDiscriminant_slit (complexDiskLevel d) (complexDiskLevel_slit d hd) θ
  have hp := sqrt_re_positive_on_slit _ hdisc
  unfold referenceDiskKernel
  rw [Complex.inv_re]
  apply div_pos hp
  apply Complex.normSq_pos.mpr
  intro hh
  rw [hh] at hp
  norm_num at hp

lemma referenceDisk_analytic : AnalyticOnNhd ℂ referenceDisk (Metric.ball 0 1) := by
  intro d hd
  exact analyticAt_const.mul (disk_angle_integral_analytic referenceDiskKernel
    referenceDiskKernel_analytic d hd)

lemma referenceDisk_positive (d : ℂ) (hd : ‖d‖ < 1) : 0 < (referenceDisk d).re := by
  have hc : Continuous (fun θ : ℝ => referenceDiskKernel (d,(θ:ℂ))) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (referenceDiskKernel_analytic d hd θ).continuousAt.comp
      (f := fun θ : ℝ => (d,(θ:ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
  have hi := hc.intervalIntegrable (μ := volume) (a := 0) (b := Real.pi/2)
  have hre := intervalIntegral.intervalIntegral_re hi
  change (∫ θ in (0:ℝ)..Real.pi/2, (referenceDiskKernel (d,(θ:ℂ))).re) =
    (∫ θ in (0:ℝ)..Real.pi/2, referenceDiskKernel (d,(θ:ℂ))).re at hre
  have hp : 0 < ∫ θ in (0:ℝ)..Real.pi/2, (referenceDiskKernel (d,(θ:ℂ))).re := by
    apply intervalIntegral.integral_pos Real.pi_div_two_pos
      (Complex.continuous_re.comp hc).continuousOn
      (fun θ _ => (referenceDiskKernel_positive d hd θ).le)
    exact ⟨0,⟨le_rfl,Real.pi_div_two_pos.le⟩,referenceDiskKernel_positive d hd 0⟩
  unfold referenceDisk
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hre]
  exact mul_pos (by positivity) hp

lemma referenceDiskKernel_real (d θ : ℝ) (hd : |d| < 1) :
    referenceDiskKernel ((d:ℂ),(θ:ℂ)) = ((delta (diskLevel d) θ)⁻¹:ℝ) := by
  have hx := diskLevel_mem d hd
  have hs : (Real.sin θ)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have hp : 0 < 1-(diskLevel d)^2*(Real.sin θ)^2 := by
    have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (diskLevel d))
    nlinarith [(sq_lt_one_iff_abs_lt_one (diskLevel d)).mpr (abs_lt.mpr hx)]
  unfold referenceDiskKernel
  rw [complexDiskLevel_real, ← Complex.ofReal_sin]
  have he : (1:ℂ) - ((diskLevel d:ℝ):ℂ)^2*(Real.sin θ:ℂ)^2 =
      ((1-(diskLevel d)^2*(Real.sin θ)^2:ℝ):ℂ) := by push_cast; rfl
  rw [he, Complex.sqrt_of_nonneg (by exact_mod_cast hp.le)]
  simp only [Complex.ofReal_re, delta, Complex.ofReal_inv]

/-- Proposition 9.1, Step 1: the principal elliptic continuation agrees
with M on the real diameter and has value one at the centre. -/
lemma referenceDisk_real (d : ℝ) (hd : |d| < 1) :
    referenceDisk (d:ℂ) = (M (diskLevel d):ℝ) := by
  unfold referenceDisk
  simp_rw [referenceDiskKernel_real d _ hd]
  rw [intervalIntegral.integral_ofReal]
  simp only [M, K, Complex.ofReal_mul]

lemma referenceDisk_zero : referenceDisk 0 = 1 := by
  have hh := referenceDisk_real 0 (by norm_num)
  norm_num [diskLevel, M, K, delta, intervalIntegral.integral_const] at hh
  simpa using hh

lemma fluxDisk_data (f : Flux) : ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F (Metric.ball 0 1) ∧
    (∀ d : ℂ, ‖d‖ < 1 → 0 < (F d).re) ∧ F 0 = 1 ∧
    (∀ d : ℝ, |d| < 1 → F (d:ℂ) = (g f (diskLevel d):ℝ)) := by
  obtain ⟨Υ,hA,hP,hupper,htrunc,hreal,hzero,ht0,hcoef,hseries⟩ := Preprint.cauchy_positive_response f
  refine ⟨fun d => Υ (complexDiskLevel d),?_,?_,?_,?_⟩
  · intro d hd
    have hdn : ‖d‖ < 1 := by simpa using hd
    apply (hA _ (complexDiskLevel_slit d hdn)).comp
    exact (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.add (analyticAt_id.pow 2)) (complexDiskLevel_denominator d hdn)
  · intro d hd
    exact hP _ (complexDiskLevel_slit d hd)
  · simpa [complexDiskLevel] using hzero
  · intro d hd
    dsimp only
    rw [complexDiskLevel_real]
    exact hreal _ (diskLevel_mem d hd)

end HarperSquare.ProveResults




