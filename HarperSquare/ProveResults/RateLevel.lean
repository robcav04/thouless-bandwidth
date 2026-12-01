import HarperSquare.ProveResults.RateTaylor

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def referenceLevelKernel (p : ℂ × ℂ) : ℂ :=
  (Complex.sqrt (1-p.1^2*(Complex.sin p.2)^2))⁻¹

def referenceLevel (z : ℂ) : ℂ :=
  ((2/Real.pi:ℝ):ℂ) * ∫ θ in (0:ℝ)..Real.pi/2, referenceLevelKernel (z,(θ:ℂ))

lemma referenceLevelKernel_analytic (z : ℂ) (hz : ‖z‖ < 1) (θ : ℝ) :
    AnalyticAt ℂ referenceLevelKernel (z,(θ:ℂ)) := by
  have hsin : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.sin p.2) (z,(θ:ℂ)) :=
    Complex.analyticAt_sin.comp analyticAt_snd
  have hD : AnalyticAt ℂ (fun p : ℂ × ℂ => 1-p.1^2*(Complex.sin p.2)^2) (z,(θ:ℂ)) :=
    analyticAt_const.sub ((analyticAt_fst.pow 2).mul (hsin.pow 2))
  have hdisc : (1-z^2*(Complex.sin (θ:ℂ))^2) ∈ Complex.slitPlane := by
    simpa only [referenceDiscriminant, ← Complex.ofReal_sin] using
      referenceDiscriminant_slit z (Or.inr ((Complex.abs_re_le_norm z).trans_lt hz)) θ
  have hS : AnalyticAt ℂ Complex.sqrt (1-z^2*(Complex.sin (θ:ℂ))^2) :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hdisc)
  have hne : Complex.sqrt (1-z^2*(Complex.sin (θ:ℂ))^2) ≠ 0 := by
    intro hh
    have hp := sqrt_re_positive_on_slit _ hdisc
    rw [hh] at hp
    norm_num at hp
  exact (AnalyticAt.comp (g := Complex.sqrt) (f := fun p : ℂ × ℂ =>
    1-p.1^2*(Complex.sin p.2)^2) hS hD).inv hne

lemma referenceLevel_analytic : AnalyticOnNhd ℂ referenceLevel (Metric.ball 0 1) := by
  intro z hz
  exact analyticAt_const.mul (disk_angle_integral_analytic referenceLevelKernel
    referenceLevelKernel_analytic z hz)

lemma referenceLevel_real (x : ℝ) (hx : |x| < 1) : referenceLevel (x:ℂ) = (M x:ℝ) := by
  have he (θ : ℝ) : referenceLevelKernel ((x:ℂ),(θ:ℂ)) = ((delta x θ)⁻¹:ℝ) := by
    have hs : (Real.sin θ)^2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have hp : 0 < 1-x^2*(Real.sin θ)^2 := by
      have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg x)
      nlinarith [sq_abs x, abs_nonneg x]
    unfold referenceLevelKernel
    rw [← Complex.ofReal_sin]
    have hh : (1:ℂ) - (x:ℂ)^2*(Real.sin θ:ℂ)^2 =
        ((1-x^2*(Real.sin θ)^2:ℝ):ℂ) := by push_cast; rfl
    rw [hh, Complex.sqrt_of_nonneg (by exact_mod_cast hp.le)]
    simp only [Complex.ofReal_re, delta, Complex.ofReal_inv]
  unfold referenceLevel
  simp_rw [he]
  rw [intervalIntegral.integral_ofReal]
  simp only [M, K, Complex.ofReal_mul]

lemma referenceDisk_eq_level (d : ℂ) : referenceDisk d = referenceLevel (complexDiskLevel d) := rfl

/-- Step 2: coefficients on the level disk are the centre coefficients
of the stopped scan minus its mean. -/
lemma levelDifference_coefficients (f : Flux) (Υ : ℂ → ℂ)
    (hΥ : AnalyticOnNhd ℂ Υ Preprint.slitPlane)
    (hreal : ∀ x ∈ band, Υ (x:ℂ) = (g f x:ℂ)) (n : ℕ) :
    diskCoefficient (Υ-referenceLevel) n = (centreError f n:ℝ) := by
  have hA : AnalyticOnNhd ℂ (Υ-referenceLevel) (Metric.ball 0 1) := by
    intro z hz
    have hn : ‖z‖ < 1 := by simpa using hz
    exact (hΥ z (Or.inr ((Complex.abs_re_le_norm z).trans_lt hn))).sub
      (referenceLevel_analytic z hz)
  rw [diskCoefficient_real_restriction _ hA]
  have he : (fun x : ℝ => (Υ-referenceLevel) (x:ℂ)) =ᶠ[𝓝 0]
      (fun x => (error f x:ℂ)) := by
    have hh : ∀ᶠ x : ℝ in 𝓝 0, x ∈ band :=
      isOpen_Ioo.mem_nhds (by constructor <;> norm_num)
    filter_upwards [hh] with x hx
    simp only [Pi.sub_apply, hreal x hx, referenceLevel_real x (abs_lt.mpr hx),
      error, Complex.ofReal_sub]
  have ht : taylor (fun x : ℝ => (Υ-referenceLevel) (x:ℂ)) n =
      taylor (fun x => (error f x:ℂ)) n := by
    unfold taylor
    rw [he.iteratedDeriv_eq]
  rw [ht]
  exact taylor_real_cast (error f) n
    (((density_analytic f 0 (by constructor <;> norm_num)).contDiffAt).sub
      reference_analytic_centre.contDiffAt)

end HarperSquare.ProveResults





