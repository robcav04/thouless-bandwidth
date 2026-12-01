import HarperSquare.MeasureTools
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare

lemma kernel_denominator_pos (a b : ℝ) (ha : |a| < 1) (hb : |b| ≤ 1) : 0 < 1-a*b := by
  have hmul : |a*b| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  linarith [le_abs_self (a*b)]

lemma cosine_kernel_integral (lam : ℝ) (hlam : |lam| < 1) :
    (∫ γ in (0:ℝ)..Real.pi, (1-lam*Real.cos γ)⁻¹) = Real.pi/Real.sqrt (1-lam^2) := by
  have hl := abs_lt.mp hlam
  have hb : 0 < 1-lam^2 := by nlinarith [mul_pos (by linarith : 0 < 1-lam) (by linarith : 0 < 1+lam)]
  have hs : 0 < Real.sqrt (1-lam^2) := Real.sqrt_pos.mpr hb
  let u : ℝ → ℝ := fun γ => (Real.cos γ-lam)/(1-lam*Real.cos γ)
  let A : ℝ → ℝ := fun γ => Real.arccos (u γ)/Real.sqrt (1-lam^2)
  have hd : ∀ γ, 0 < 1-lam*Real.cos γ := fun γ =>
    kernel_denominator_pos lam (Real.cos γ) hlam (Real.abs_cos_le_one γ)
  have hu : ∀ γ ∈ Ioo 0 Real.pi, -1 < u γ ∧ u γ < 1 := by
    intro γ hγ
    have hc₁ : -1 < Real.cos γ := by
      simpa using Real.strictAntiOn_cos ⟨hγ.1.le, hγ.2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hγ.2
    have hc₂ : Real.cos γ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hγ.1.le, hγ.2.le⟩ hγ.1
    constructor
    · apply (lt_div_iff₀ (hd γ)).mpr
      nlinarith [mul_pos (by linarith : 0 < 1-lam) (by linarith : 0 < 1+Real.cos γ)]
    · apply (div_lt_one (hd γ)).mpr
      nlinarith [mul_pos (by linarith : 0 < 1+lam) (by linarith : 0 < 1-Real.cos γ)]
  have hroot : ∀ γ ∈ Ioo 0 Real.pi,
      Real.sqrt (1-u γ^2) = Real.sqrt (1-lam^2)*Real.sin γ/(1-lam*Real.cos γ) := by
    intro γ hγ
    have hsin := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
    have hid : 1-u γ^2 = (1-lam^2)*(Real.sin γ)^2/(1-lam*Real.cos γ)^2 := by
      dsimp [u]
      have he : (1-lam*Real.cos γ)^2-(Real.cos γ-lam)^2 =
          (1-lam^2)*(Real.sin γ)^2 := by
        linear_combination (lam^2-1)*(Real.sin_sq_add_cos_sq γ)
      calc
        _ = ((1-lam*Real.cos γ)^2-(Real.cos γ-lam)^2)/(1-lam*Real.cos γ)^2 := by
          symm
          rw [sub_div, div_self (pow_ne_zero 2 (hd γ).ne'), div_pow]
        _ = _ := by rw [he]
    rw [hid, Real.sqrt_div (by positivity), Real.sqrt_mul hb.le,
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hsin, abs_of_pos (hd γ)]
  have hA : Continuous A :=
    (Real.continuous_arccos.comp ((Real.continuous_cos.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      (fun γ => (hd γ).ne'))).div_const _
  have hderiv : ∀ γ ∈ Ioo 0 Real.pi, HasDerivAt A ((1-lam*Real.cos γ)⁻¹) γ := by
    intro γ hγ
    have hdU := ((Real.hasDerivAt_cos γ).sub_const lam).div
      ((hasDerivAt_const γ (1:ℝ)).sub ((Real.hasDerivAt_cos γ).const_mul lam)) (hd γ).ne'
    have hdA := ((Real.hasDerivAt_arccos (ne_of_gt (hu γ hγ).1)
      (ne_of_lt (hu γ hγ).2)).comp γ hdU).div_const (Real.sqrt (1-lam^2))
    convert hdA using 1
    dsimp [A, u] at *
    rw [hroot γ hγ]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    field_simp [hs.ne', (hd γ).ne', hsin.ne']
    rw [Real.sq_sqrt hb.le]
    ring
  have hint : IntervalIntegrable (fun γ => (1-lam*Real.cos γ)⁻¹) volume 0 Real.pi :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀
      (fun γ => (hd γ).ne')).intervalIntegrable (μ := volume) (a := 0) (b := Real.pi)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hA.continuousOn hderiv hint
  have hpi : u Real.pi = -1 := by
    dsimp [u]
    rw [Real.cos_pi]
    apply (div_eq_iff (by linarith : (1-lam*(-1)) ≠ 0)).mpr
    ring
  have hzero : u 0 = 1 := by simp [u, (by linarith : 1-lam ≠ 0)]
  simpa only [A, hpi, hzero, Real.arccos_neg_one, Real.arccos_one, zero_div, sub_zero] using hi

lemma interval_integral_eq_closedBand (h : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..1, h x) = ∫ x in closedBand, h x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact setIntegral_congr_set Ioc_ae_eq_Icc

end HarperSquare
