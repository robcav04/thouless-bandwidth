import HarperSquare.ProveResults.RatePolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def radialIntensityIntegral (F : ℂ → ℂ) (a d : ℝ) (N : ℕ) : ℝ :=
  ∫ k : Circle, truncatedIntensity d N k*(F ((a:ℂ)*fourier 1 k)).re
    ∂AddCircle.haarAddCircle

lemma truncatedIntensity_continuous (d : ℝ) (N : ℕ) : Continuous (truncatedIntensity d N) :=
  continuous_const.mul ((geometricCircle d N).continuous.norm.pow 2)

lemma circle_poisson_continuous (d : ℝ) (hd : |d| < 1) :
    Continuous (fun k : Circle => poissonKernel 0 (d:ℂ) (fourier 1 k)) := by
  simp_rw [circle_poisson_formula]
  apply continuous_const.div (by fun_prop)
  intro k
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have hh := congrArg norm (sub_eq_zero.mp he)
  simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    fourier_point_norm, mul_one] at hh
  linarith

lemma radialIntensity_integrable (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (a : ℝ) (ha : 0 ≤ a ∧ a < 1)
    (d : ℝ) (N : ℕ) :
    Integrable (fun k : Circle => truncatedIntensity d N k*(F ((a:ℂ)*fourier 1 k)).re)
      AddCircle.haarAddCircle := by
  exact ((truncatedIntensity_continuous d N).mul
    (Complex.continuous_re.comp (radialMap F hF a ha).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Step 3: positivity lets the pointwise relative bounds for the
truncated kernel pass to its integrals against both radial densities. -/
lemma radialIntensity_bounds (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hP : ∀ z : ℂ, ‖z‖ < 1 → 0 < (F z).re)
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) (d : ℝ) (hd : |d| < 1) (N : ℕ) :
    (1-|d|^N)^2*(F ((a:ℂ)*d)).re ≤ radialIntensityIntegral F a d N ∧
    radialIntensityIntegral F a d N ≤ (1+|d|^N)^2*(F ((a:ℂ)*d)).re := by
  have hi := radialIntensity_integrable F hF a ha d N
  have hpint : Integrable (fun k : Circle => poissonKernel 0 (d:ℂ) (fourier 1 k)*
      (F ((a:ℂ)*fourier 1 k)).re) AddCircle.haarAddCircle := by
    exact ((circle_poisson_continuous d hd).mul
      (Complex.continuous_re.comp (radialMap F hF a ha).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hp (k : Circle) : 0 ≤ (F ((a:ℂ)*fourier 1 k)).re := by
    apply (hP _ _).le
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1,
      fourier_point_norm, mul_one] using ha.2
  have hlo := integral_mono (hpint.const_mul ((1-|d|^N)^2)) hi
    (fun k => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (truncatedIntensity_bounds d hd N k).1 (hp k))
  have hup := integral_mono hi (hpint.const_mul ((1+|d|^N)^2))
    (fun k => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (truncatedIntensity_bounds d hd N k).2 (hp k))
  have hpmean := radial_poisson_identity F hF a ha d hd
  change (∫ k : Circle, poissonKernel 0 (d:ℂ) (fourier 1 k)*
    (F ((a:ℂ)*fourier 1 k)).re ∂AddCircle.haarAddCircle) = (F ((a:ℂ)*d)).re at hpmean
  rw [integral_const_mul, hpmean] at hlo hup
  exact ⟨hlo,hup⟩

end HarperSquare.ProveResults
