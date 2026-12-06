import HarperSquare.FoldProofs.CatalanIntegral
import HarperSquare.EllipticTools
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem angle_slice (ψ : ℝ) (hψ : ψ ∈ Ioo 0 (Real.pi/2)) :
    IntervalIntegrable (fun x => (delta x ψ)⁻¹) volume (-1) 1 ∧
      (∫ x in (-1:ℝ)..1, (delta x ψ)⁻¹) = 2*ψ/Real.sin ψ := by
  let u := Real.sin ψ
  have hu : 0 < u := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
  have hu1 : u < 1 := by
    have hh := Real.strictMonoOn_sin
      ⟨by linarith [hψ.1, Real.pi_pos], hψ.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hψ.2
    simpa [u] using hh
  have hb (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |u*x| < 1 := by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_of_le_one_right hu.le (abs_le.mpr hx)).trans_lt hu1
  have hd (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : delta x ψ ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    have hh := (sq_lt_one_iff_abs_lt_one (u*x)).mpr (hb x hx)
    change 0 < 1-x^2*Real.sin ψ^2
    dsimp [u] at hh
    nlinarith
  have hi : IntervalIntegrable (fun x => (delta x ψ)⁻¹) volume (-1) 1 := by
    have hc : ContinuousOn (fun x => (delta x ψ)⁻¹) (Icc (-1:ℝ) 1) :=
      ContinuousOn.inv₀ (by unfold delta; fun_prop) hd
    exact hc.intervalIntegrable_of_Icc (by norm_num : (-1:ℝ) ≤ 1)
  let A : ℝ → ℝ := fun x => Real.arcsin (u*x)/u
  have ha : Continuous A := (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)).div_const u
  have hda : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt A ((delta x ψ)⁻¹) x := by
    intro x hx
    have hux := abs_lt.mp (hb x ⟨hx.1.le, hx.2.le⟩)
    have hh := ((Real.hasDerivAt_arcsin (ne_of_gt hux.1) (ne_of_lt hux.2)).comp x
      ((hasDerivAt_id x).const_mul u)).div_const u
    convert hh using 1
    dsimp [A, delta, u]
    rw [show 1-(Real.sin ψ*x)^2 = 1-x^2*Real.sin ψ^2 by ring]
    field_simp
    rfl
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) ha.continuousOn hda hi
  refine ⟨hi, ?_⟩
  rw [hFTC]
  simp only [A, mul_one, mul_neg_one, Real.arcsin_neg]
  rw [Real.arcsin_sin (by linarith [hψ.1, Real.pi_pos]) hψ.2.le]
  ring

theorem angle_ratio_integrable : IntervalIntegrable (fun ψ : ℝ => ψ/Real.sin ψ)
    volume 0 (Real.pi/2) := by
  have hm : AEStronglyMeasurable (fun ψ : ℝ => ψ/Real.sin ψ)
      (volume.restrict (Ioc (0:ℝ) (Real.pi/2))) := (by fun_prop : Measurable (fun ψ : ℝ => ψ/Real.sin ψ)).aestronglyMeasurable
  have hne : ∀ᵐ ψ : ℝ, ψ ≠ Real.pi/2 := by
    rw [ae_iff]
    simpa using (measure_singleton (Real.pi/2) : volume {Real.pi/2} = 0)
  have hb : ∀ᵐ ψ ∂volume.restrict (Ioc (0:ℝ) (Real.pi/2)),
      ‖ψ/Real.sin ψ‖ ≤ Real.pi/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with ψ hψ hψ'
    have hψ2 : ψ < Real.pi/2 := lt_of_le_of_ne hψ.2 hψ'
    have hs := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [Real.pi_pos])
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hψ.1 hs), div_le_iff₀ hs]
    have hj := Real.mul_le_sin hψ.1.le hψ2.le
    have hh := mul_le_mul_of_nonneg_left hj Real.pi_div_two_pos.le
    field_simp at hh
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
  exact (integrable_const (Real.pi/2)).mono' hm hb

theorem reference_angle_integral :
    4*(∫ x in (-1:ℝ)..1, M x) =
      (16/Real.pi)*(∫ ψ in (0:ℝ)..Real.pi/2, ψ/Real.sin ψ) := by
  let μ := volume.restrict (Ioc (0:ℝ) (Real.pi/2))
  let ν := volume.restrict (Ioc (-1:ℝ) 1)
  let F : ℝ × ℝ → ℝ := fun z => (delta z.2 z.1)⁻¹
  have hae : ∀ᵐ ψ ∂μ, ψ ∈ Ioo 0 (Real.pi/2) := by
    have hne : ∀ᵐ ψ : ℝ, ψ ≠ Real.pi/2 := by
      rw [ae_iff]
      simpa using (measure_singleton (Real.pi/2) : volume {Real.pi/2} = 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with ψ hψ hψ'
    exact ⟨hψ.1, lt_of_le_of_ne hψ.2 hψ'⟩
  have hm : AEStronglyMeasurable F (μ.prod ν) :=
    (by dsimp [F, delta]; fun_prop : Measurable F).aestronglyMeasurable
  have hs : (fun ψ => ∫ x, ‖F (ψ,x)‖ ∂ν) =ᵐ[μ] (fun ψ => 2*(ψ/Real.sin ψ)) := by
    filter_upwards [hae] with ψ hψ
    have he : (fun x => ‖F (ψ,x)‖) = (fun x => (delta x ψ)⁻¹) := by
      funext x
      simp only [F, Real.norm_eq_abs]
      exact abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [he]
    change (∫ x in Ioc (-1:ℝ) 1, (delta x ψ)⁻¹) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), (angle_slice ψ hψ).2]
    ring
  have hi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [hae] with ψ hψ
      exact (angle_slice ψ hψ).1.1
    · have hh := angle_ratio_integrable.const_mul 2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le] at hh
      exact hh.congr hs.symm
  have hiSwap := integral_integral_swap (μ := μ) (ν := ν)
    (f := fun ψ x => F (ψ,x)) hi
  have hslice : (fun ψ => ∫ x, F (ψ,x) ∂ν) =ᵐ[μ] (fun ψ => 2*(ψ/Real.sin ψ)) := by
    filter_upwards [hae] with ψ hψ
    change (∫ x in Ioc (-1:ℝ) 1, (delta x ψ)⁻¹) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), (angle_slice ψ hψ).2]
    ring
  have hM (x : ℝ) : M x = (2/Real.pi)*(∫ ψ, F (ψ,x) ∂μ) := by
    rw [M, K, intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp_rw [hM]
  rw [integral_const_mul, ← hiSwap, integral_congr_ae hslice, integral_const_mul,
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  ring

end HarperSquare.FoldProofs
