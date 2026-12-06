import HarperSquare.ProveResults.RateRadialMoments
import HarperSquare.ProveResults.RateComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def geometricCircle (d : ℝ) (N : ℕ) : C(Circle,ℂ) :=
  ∑ j ∈ Finset.range N, (d:ℂ)^j • fourier (j:ℤ)

def truncatedIntensity (d : ℝ) (N : ℕ) (k : Circle) : ℝ :=
  (1-d^2)*‖geometricCircle d N k‖^2

lemma geometricCircle_eq (d : ℝ) (N : ℕ) (k : Circle) :
    geometricCircle d N k = ∑ j ∈ Finset.range N, ((d:ℂ)*fourier 1 k)^j := by
  simp only [geometricCircle, ContinuousMap.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_pow, fourier_nat_power]

lemma circle_poisson_denominator (d : ℝ) (k : Circle) :
    ‖fourier 1 k-(d:ℂ)‖^2 = ‖1-(d:ℂ)*fourier 1 k‖^2 := by
  have hn : Complex.normSq (fourier 1 k) = 1 := by
    rw [Complex.normSq_eq_norm_sq, fourier_point_norm, one_pow]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, mul_zero, zero_mul, sub_zero, add_zero] at *
  linear_combination (1-d^2)*hn

lemma circle_poisson_formula (d : ℝ) (k : Circle) :
    poissonKernel 0 (d:ℂ) (fourier 1 k) =
      (1-d^2)/‖1-(d:ℂ)*fourier 1 k‖^2 := by
  rw [poissonKernel]
  simp only [sub_zero, fourier_point_norm, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, one_pow, circle_poisson_denominator]

lemma circle_poisson_positive (d : ℝ) (hd : |d| < 1) (k : Circle) :
    0 < poissonKernel 0 (d:ℂ) (fourier 1 k) := by
  rw [circle_poisson_formula]
  apply div_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one d).mpr hd))
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    fourier_point_norm, mul_one] at hn
  linarith

/-- Step 3: the nonnegative truncated geometric intensity is the Poisson
kernel times the squared remainder. -/
lemma truncatedIntensity_factor (d : ℝ) (hd : |d| < 1) (N : ℕ) (k : Circle) :
    truncatedIntensity d N k =
      ‖1-((d:ℂ)*fourier 1 k)^N‖^2 * poissonKernel 0 (d:ℂ) (fourier 1 k) := by
  have hn : 1-(d:ℂ)*fourier 1 k ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      fourier_point_norm, mul_one] at hh
    linarith
  have he := congrArg (fun z : ℂ => ‖z‖^2)
    (geom_sum_mul_neg ((d:ℂ)*fourier 1 k) N)
  rw [norm_mul, mul_pow] at he
  rw [truncatedIntensity, geometricCircle_eq, circle_poisson_formula]
  field_simp [norm_ne_zero_iff.mpr hn]
  linear_combination (1-d^2)*he

lemma truncatedIntensity_bounds (d : ℝ) (hd : |d| < 1) (N : ℕ) (k : Circle) :
    (1-|d|^N)^2*poissonKernel 0 (d:ℂ) (fourier 1 k) ≤ truncatedIntensity d N k ∧
    truncatedIntensity d N k ≤ (1+|d|^N)^2*poissonKernel 0 (d:ℂ) (fourier 1 k) := by
  have hn : ‖((d:ℂ)*fourier 1 k)^N‖ = |d|^N := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_point_norm, mul_one]
  have hlow := norm_sub_norm_le (1:ℂ) (((d:ℂ)*fourier 1 k)^N)
  have hupp := norm_sub_le (1:ℂ) (((d:ℂ)*fourier 1 k)^N)
  rw [norm_one, hn] at hlow hupp
  have hr : |d|^N ≤ 1 := pow_le_one₀ (abs_nonneg d) hd.le
  have hs₁ : (1-|d|^N)^2 ≤ ‖1-((d:ℂ)*fourier 1 k)^N‖^2 := by
    nlinarith [norm_nonneg (1-((d:ℂ)*fourier 1 k)^N)]
  have hs₂ : ‖1-((d:ℂ)*fourier 1 k)^N‖^2 ≤ (1+|d|^N)^2 := by
    nlinarith [norm_nonneg (1-((d:ℂ)*fourier 1 k)^N), pow_nonneg (abs_nonneg d) N]
  rw [truncatedIntensity_factor d hd]
  exact ⟨mul_le_mul_of_nonneg_right hs₁ (circle_poisson_positive d hd k).le,
    mul_le_mul_of_nonneg_right hs₂ (circle_poisson_positive d hd k).le⟩

end HarperSquare.ProveResults


