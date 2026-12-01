import HarperSquare.EdgeSteps.ReferenceLawTests

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

def clampUnit (r : ℝ) : ℝ := max (-1) (min 1 r)

lemma clampUnit_mem (r : ℝ) : clampUnit r ∈ closedBand := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

lemma clampUnit_eq (r : ℝ) (hr : r ∈ closedBand) : clampUnit r = r := by
  simp [clampUnit,min_eq_right hr.2,max_eq_right hr.1]

def boundedFoldKernel (x r : ℝ) : ℝ := (1-clampUnit r*x)⁻¹

lemma boundedFoldKernel_measurable (x : ℝ) : Measurable (boundedFoldKernel x) := by
  unfold boundedFoldKernel clampUnit
  fun_prop

lemma boundedFoldKernel_bound (x : ℝ) (hx : |x| < 1) (r : ℝ) :
    |boundedFoldKernel x r| ≤ (1-|x|)⁻¹ := by
  have hr := clampUnit_mem r
  have hm : |clampUnit r*x| ≤ |x| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hr) (abs_nonneg x)).trans_eq (one_mul _)
  have ha : 0 < 1-|x| := by linarith
  have hd : 1-|x| ≤ 1-clampUnit r*x := by linarith [le_abs_self (clampUnit r*x)]
  have hp : 0 < 1-clampUnit r*x := ha.trans_le hd
  unfold boundedFoldKernel
  rw [abs_of_pos (inv_pos.mpr hp)]
  exact (inv_le_inv₀ hp ha).mpr hd

lemma referenceFold_supported : referenceFold closedBandᶜ = 0 := by
  apply FoldProofs.density_support
  intro r hr
  simp [not_lt.mpr hr]

/-- Proposition 9.4, first paragraph, after the law has been computed
from its conditional densities: evaluate the sign average, then the
tangent integral, then the defining elliptic integral. A bounded extension
of the kernel is used only to invoke the already established test identity. -/
theorem reference_representation (x : ℝ) (hx : |x| < 1) :
    M x = foldTransform referenceFold x := by
  let Φ := boundedFoldKernel x
  have htest := signedAngle_integral Φ (boundedFoldKernel_measurable x)
    ((1-|x|)⁻¹) (boundedFoldKernel_bound x hx)
  have he (ψ₁ ψ₂ : ℝ) :
      Φ (twoAngleRadius (Real.sin ψ₁) ψ₂) =
        (1-twoAngleRadius (Real.sin ψ₁) ψ₂*x)⁻¹ ∧
      Φ (-twoAngleRadius (Real.sin ψ₁) ψ₂) =
        (1+twoAngleRadius (Real.sin ψ₁) ψ₂*x)⁻¹ := by
    obtain ⟨hr0,hr1⟩ := twoAngleRadius_bounds (Real.sin ψ₁) ψ₂ (Real.abs_sin_le_one ψ₁)
    constructor
    · dsimp [Φ,boundedFoldKernel]
      rw [clampUnit_eq _ ⟨by linarith,hr1⟩]
    · dsimp [Φ,boundedFoldKernel]
      rw [clampUnit_eq _ ⟨by linarith,by linarith⟩]
      ring
  simp_rw [(he _ _).1,(he _ _).2] at htest
  rw [two_angle_kernel_average x hx,signedAngleLaw_eq_referenceFold] at htest
  have ha : ∀ᵐ r ∂referenceFold, r ∈ closedBand := mem_ae_iff.mpr referenceFold_supported
  have hread : (∫ r, Φ r ∂referenceFold) = ∫ r, (1-r*x)⁻¹ ∂referenceFold := by
    apply integral_congr_ae
    filter_upwards [ha] with r hr
    dsimp [Φ,boundedFoldKernel]
    rw [clampUnit_eq r hr]
  have hs : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.mpr
    (by nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr hx])).ne'
  unfold foldTransform
  rw [← hread,htest]
  field_simp

end HarperSquare.EdgeSteps
